package dev.gemsmp;

import io.papermc.paper.advancement.AdvancementDisplay;
import net.kyori.adventure.text.Component;
import net.kyori.adventure.text.format.NamedTextColor;
import net.kyori.adventure.text.format.TextColor;
import net.kyori.adventure.text.format.TextDecoration;
import net.kyori.adventure.text.minimessage.MiniMessage;
import net.kyori.adventure.title.Title;
import org.bukkit.*;
import org.bukkit.attribute.Attribute;
import org.bukkit.attribute.AttributeInstance;
import org.bukkit.attribute.AttributeModifier;
import org.bukkit.block.Block;
import org.bukkit.command.*;
import org.bukkit.damage.DamageSource;
import org.bukkit.damage.DamageType;
import org.bukkit.entity.*;
import org.bukkit.event.*;
import org.bukkit.event.block.BlockBreakEvent;
import org.bukkit.event.block.BlockExplodeEvent;
import org.bukkit.event.block.BlockPlaceEvent;
import org.bukkit.event.entity.*;
import org.bukkit.event.player.*;
import org.bukkit.inventory.ItemStack;
import org.bukkit.inventory.meta.BookMeta;
import org.bukkit.plugin.java.JavaPlugin;
import org.bukkit.plugin.messaging.PluginMessageListener;
import org.bukkit.potion.PotionEffect;
import org.bukkit.potion.PotionEffectType;
import org.bukkit.scheduler.BukkitRunnable;
import org.bukkit.util.RayTraceResult;
import org.bukkit.util.Vector;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

import java.io.File;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.file.Files;
import java.nio.file.StandardCopyOption;
import java.sql.*;
import java.text.SimpleDateFormat;
import java.time.Duration;
import java.util.*;
import java.util.Date;
import java.util.concurrent.*;
import java.util.concurrent.atomic.AtomicLong;
import java.util.function.BiConsumer;
import java.util.function.Consumer;

public final class GemSMP extends JavaPlugin implements Listener, PluginMessageListener {

    private static final MiniMessage MINI = MiniMessage.miniMessage();
    private static final String[] KEYS = {"R", "F", "G", "V", "B"};

    private final Map<UUID, PlayerGemData> playerCache = new ConcurrentHashMap<>();
    private final Map<UUID, ShieldState> shields = new ConcurrentHashMap<>();
    private final Map<UUID, UltimateState> ultimates = new ConcurrentHashMap<>();
    private final Map<UUID, Long> bloomHealExpiry = new ConcurrentHashMap<>();
    private final Map<BlockKey, Material> temporaryBlocks = new ConcurrentHashMap<>();

    private final Map<UUID, Long> lastCombatAt = new ConcurrentHashMap<>();
    private final Map<UUID, Long> voltProcCooldown = new ConcurrentHashMap<>();
    private final Map<UUID, Long> netRateLimit = new ConcurrentHashMap<>();
    private final Set<UUID> hudDirty = ConcurrentHashMap.newKeySet();
    private final Map<UUID, String> lastHud = new ConcurrentHashMap<>();
    private final Set<UUID> venomApplying = ConcurrentHashMap.newKeySet();
    private final Set<UUID> reflectGuard = ConcurrentHashMap.newKeySet();

    private final Set<String> placedBlockCoords = Collections.synchronizedSet(new LinkedHashSet<>());
    private final Set<UUID> rewardedMobs = Collections.synchronizedSet(new LinkedHashSet<>());

    private static final Set<Material> VALUABLE_ORES = EnumSet.of(
        Material.COAL_ORE, Material.DEEPSLATE_COAL_ORE,
        Material.IRON_ORE, Material.DEEPSLATE_IRON_ORE,
        Material.COPPER_ORE, Material.DEEPSLATE_COPPER_ORE,
        Material.GOLD_ORE, Material.DEEPSLATE_GOLD_ORE,
        Material.REDSTONE_ORE, Material.DEEPSLATE_REDSTONE_ORE,
        Material.LAPIS_ORE, Material.DEEPSLATE_LAPIS_ORE,
        Material.DIAMOND_ORE, Material.DEEPSLATE_DIAMOND_ORE,
        Material.EMERALD_ORE, Material.DEEPSLATE_EMERALD_ORE,
        Material.NETHER_QUARTZ_ORE, Material.NETHER_GOLD_ORE,
        Material.ANCIENT_DEBRIS
    );

    private NamespacedKey speedModifierKey;
    private NamespacedKey kbModifierKey;

    private final Object dbLock = new Object();
    private ExecutorService dbExecutor;
    private File dbFile;
    private File backupDir;
    private Connection dbConnection;

    // ==================== LIFECYCLE ====================

    @Override
    public void onEnable() {
        setupDefaults();
        if (!getConfig().getBoolean("enabled", true)) {
            getLogger().warning("GemSMP is disabled in config.yml.");
            return;
        }

        this.speedModifierKey = new NamespacedKey(this, "gem_passive_speed");
        this.kbModifierKey = new NamespacedKey(this, "gem_passive_kb");
        this.dbExecutor = Executors.newSingleThreadExecutor(r -> {
            Thread t = new Thread(r, "GemSMP-DB");
            t.setDaemon(true);
            return t;
        });

        if (!initDatabase()) {
            getLogger().severe("Failed to initialize SQLite database. Disabling GemSMP.");
            shutdownExecutor();
            getServer().getPluginManager().disablePlugin(this);
            return;
        }

        String channel = getConfig().getString("network.channel", "gemsmp:ability");
        getServer().getMessenger().registerIncomingPluginChannel(this, channel, this);
        getServer().getPluginManager().registerEvents(this, this);

        registerCommands();

        for (Player p : Bukkit.getOnlinePlayers()) {
            PlayerGemData data = loadOrCreatePlayer(p.getUniqueId(), p.getName());
            if (data != null) {
                playerCache.put(p.getUniqueId(), data);
                reapplyPassives(p, data);
                hudDirty.add(p.getUniqueId());
            }
        }

        startRepeatingTasks();
        getLogger().info("GemSMP v2.0 enabled (Java 25 / Paper 26.3, 20 gems / 120 powers).");
    }

    @Override
    public void onDisable() {
        Bukkit.getScheduler().cancelTasks(this);

        String channel = getConfig().getString("network.channel", "gemsmp:ability");
        getServer().getMessenger().unregisterIncomingPluginChannel(this, channel, this);

        cleanupAllTempStates();
        for (Player p : Bukkit.getOnlinePlayers()) {
            clearAttributeModifiers(p);
        }

        saveAllSync();
        shutdownExecutor();
        closeDatabase();
        playerCache.clear();
        getLogger().info("GemSMP v2.0 disabled cleanly.");
    }

    private void shutdownExecutor() {
        if (dbExecutor == null) return;
        dbExecutor.shutdown();
        try {
            if (!dbExecutor.awaitTermination(5, TimeUnit.SECONDS)) {
                dbExecutor.shutdownNow();
            }
        } catch (InterruptedException e) {
            dbExecutor.shutdownNow();
            Thread.currentThread().interrupt();
        }
    }

    private void setupDefaults() {
        var cfg = getConfig();
        cfg.addDefault("enabled", true);
        cfg.addDefault("assignment.random-on-first-join", true);
        cfg.addDefault("pvp.enabled", true);
        cfg.addDefault("pvp.respect-world-pvp", true);
        cfg.addDefault("pvp.respect-spawn-protection", true);
        cfg.addDefault("pvp.ally-safe", true);
        cfg.addDefault("pvp.damage-passive-mobs", false);
        cfg.addDefault("pvp.boss-damage-multiplier", 1.0);
        cfg.addDefault("guidebook.give-on-first-join", true);
        cfg.addDefault("textures.custom-font-icons", true);
        cfg.addDefault("textures.custom-guidebook-model", true);
        cfg.addDefault("storage.backup-interval-minutes", 30);
        cfg.addDefault("storage.max-backups", 10);
        cfg.addDefault("network.protocol-version", 1);
        cfg.addDefault("network.channel", "gemsmp:ability");
        cfg.addDefault("network.request-rate-limit-ms", 150);
        cfg.addDefault("hud.enabled", true);
        cfg.addDefault("hud.update-interval-ticks", 10);
        cfg.addDefault("cooldowns.standard-seconds", 30);
        cfg.addDefault("cooldowns.ultimate-seconds", 120);
        cfg.addDefault("durations.standard-seconds", 6);
        cfg.addDefault("durations.ultimate-seconds", 8);
        cfg.addDefault("abilities.projectile-range", 24.0);
        cfg.addDefault("abilities.area-radius", 6.5);
        cfg.addDefault("abilities.max-entities-per-area", 24);
        cfg.addDefault("abilities.base-projectile-damage", 6.0);
        cfg.addDefault("abilities.base-area-damage", 7.0);
        cfg.addDefault("abilities.base-ultimate-damage", 10.0);
        cfg.addDefault("progression.levels.1", 0L);
        cfg.addDefault("progression.levels.2", 500L);
        cfg.addDefault("progression.levels.3", 1500L);
        cfg.addDefault("progression.levels.4", 3500L);
        cfg.addDefault("progression.levels.5", 7000L);
        cfg.addDefault("progression.rewards.ordinary-block", 3L);
        cfg.addDefault("progression.rewards.valuable-ore", 12L);
        cfg.addDefault("progression.rewards.hostile-mob", 8L);
        cfg.addDefault("progression.rewards.elite-mob", 20L);
        cfg.addDefault("progression.rewards.boss-mob", 20L);
        cfg.addDefault("progression.rewards.major-advancement", 50L);
        cfg.options().copyDefaults(true);
        saveConfig();
    }

    private void registerCommands() {
        var gemHandler = new GemCommands();
        PluginCommand gemCmd = getCommand("gem");
        if (gemCmd != null) {
            gemCmd.setExecutor(gemHandler);
            gemCmd.setTabCompleter(gemHandler);
        }
        PluginCommand listCmd = getCommand("gemlist");
        if (listCmd != null) {
            listCmd.setExecutor(gemHandler);
        }
        PluginCommand adminCmd = getCommand("gemadmin");
        if (adminCmd != null) {
            adminCmd.setExecutor(gemHandler);
            adminCmd.setTabCompleter(gemHandler);
        }
    }

    private void startRepeatingTasks() {
        Bukkit.getScheduler().runTaskTimer(this, this::tickPassives, 40L, 40L);

        long hudTicks = Math.max(5L, getConfig().getLong("hud.update-interval-ticks", 10L));
        Bukkit.getScheduler().runTaskTimer(this, this::tickHud, hudTicks, hudTicks);

        Bukkit.getScheduler().runTaskTimer(this, this::flushDirtySnapshotsAsync, 20L * 60, 20L * 60);

        long backupMins = Math.max(5L, getConfig().getLong("storage.backup-interval-minutes", 30));
        Bukkit.getScheduler().runTaskTimer(this, () -> {
            if (dbExecutor != null && !dbExecutor.isShutdown()) {
                dbExecutor.execute(this::backupDatabase);
            }
        }, 20L * 60 * backupMins, 20L * 60 * backupMins);
    }
    // ==================== SQLITE STORAGE ====================

    private static final String UPSERT_SQL = """
        INSERT INTO gem_players (uuid, username, gem, level, total_xp, cooldowns, first_join_complete, last_saved)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?)
        ON CONFLICT(uuid) DO UPDATE SET
            username = excluded.username,
            gem = excluded.gem,
            level = excluded.level,
            total_xp = excluded.total_xp,
            cooldowns = excluded.cooldowns,
            first_join_complete = excluded.first_join_complete,
            last_saved = excluded.last_saved
    """;

    private boolean initDatabase() {
        synchronized (dbLock) {
            try {
                File storageDir = new File(getDataFolder(), "storage");
                if (!storageDir.exists() && !storageDir.mkdirs()) return false;
                this.backupDir = new File(getDataFolder(), "backups");
                if (!backupDir.exists() && !backupDir.mkdirs()) return false;

                this.dbFile = new File(storageDir, "players.db");
                try {
                    Class.forName("org.sqlite.JDBC");
                } catch (ClassNotFoundException e) {
                    getLogger().severe("Missing SQLite JDBC driver (org.sqlite.JDBC). Shade sqlite-jdbc or add it to plugin.yml libraries.");
                    return false;
                }

                this.dbConnection = DriverManager.getConnection("jdbc:sqlite:" + dbFile.getAbsolutePath());
                try (Statement st = dbConnection.createStatement()) {
                    st.execute("PRAGMA journal_mode=WAL");
                    st.execute("PRAGMA synchronous=NORMAL");
                    st.execute("PRAGMA busy_timeout=5000");
                    st.execute("""
                        CREATE TABLE IF NOT EXISTS gem_players (
                            uuid TEXT PRIMARY KEY,
                            username TEXT NOT NULL,
                            gem TEXT,
                            level INTEGER NOT NULL DEFAULT 1,
                            total_xp INTEGER NOT NULL DEFAULT 0,
                            cooldowns TEXT NOT NULL DEFAULT '',
                            first_join_complete INTEGER NOT NULL DEFAULT 0,
                            last_saved INTEGER NOT NULL DEFAULT 0
                        )
                    """);
                    st.execute("CREATE INDEX IF NOT EXISTS idx_gem_players_name ON gem_players(username)");
                }
                return true;
            } catch (SQLException e) {
                getLogger().severe("SQLite error: " + e.getMessage());
                return false;
            }
        }
    }

    private PlayerGemData loadPlayer(UUID uuid) {
        synchronized (dbLock) {
            if (dbConnection == null) return null;
            try (PreparedStatement ps = dbConnection.prepareStatement(
                "SELECT uuid, username, gem, level, total_xp, cooldowns, first_join_complete, last_saved FROM gem_players WHERE uuid = ?")) {
                ps.setString(1, uuid.toString());
                try (ResultSet rs = ps.executeQuery()) {
                    return rs.next() ? mapRow(rs) : null;
                }
            } catch (SQLException e) {
                getLogger().severe("Load failed for " + uuid + ": " + e.getMessage());
                return null;
            }
        }
    }

    private PlayerGemData loadByUsername(String name) {
        synchronized (dbLock) {
            if (dbConnection == null) return null;
            try (PreparedStatement ps = dbConnection.prepareStatement(
                "SELECT uuid, username, gem, level, total_xp, cooldowns, first_join_complete, last_saved FROM gem_players WHERE LOWER(username) = LOWER(?) LIMIT 1")) {
                ps.setString(1, name);
                try (ResultSet rs = ps.executeQuery()) {
                    return rs.next() ? mapRow(rs) : null;
                }
            } catch (SQLException e) {
                getLogger().severe("Load failed for " + name + ": " + e.getMessage());
                return null;
            }
        }
    }

    private PlayerGemData loadOrCreatePlayer(UUID uuid, String username) {
        PlayerGemData existing = loadPlayer(uuid);
        if (existing != null) {
            if (!existing.username.equals(username)) {
                existing.username = username;
                existing.markDirty();
            }
            return existing;
        }
        GemType gem = getConfig().getBoolean("assignment.random-on-first-join", true)
            ? GemType.values()[ThreadLocalRandom.current().nextInt(GemType.values().length)]
            : null;
        PlayerGemData created = new PlayerGemData(uuid, username, gem, 1, 0L, new HashMap<>(), false);
        created.markDirty();
        saveSnapshotsSync(List.of(created.snapshot(this)));
        return created;
    }

    private void bindSnapshot(PreparedStatement ps, PlayerSnapshot snap) throws SQLException {
        ps.setString(1, snap.uuid().toString());
        ps.setString(2, snap.username());
        ps.setString(3, snap.gemName());
        ps.setInt(4, snap.level());
        ps.setLong(5, snap.totalXp());
        ps.setString(6, snap.cooldowns());
        ps.setInt(7, snap.firstJoinComplete() ? 1 : 0);
        ps.setLong(8, System.currentTimeMillis());
    }

    private void saveSnapshotsSync(List<PlayerSnapshot> snaps) {
        if (snaps == null || snaps.isEmpty()) return;
        synchronized (dbLock) {
            if (dbConnection == null) return;
            boolean prevAuto = true;
            try {
                prevAuto = dbConnection.getAutoCommit();
                dbConnection.setAutoCommit(false);
                try (PreparedStatement ps = dbConnection.prepareStatement(UPSERT_SQL)) {
                    for (PlayerSnapshot snap : snaps) {
                        bindSnapshot(ps, snap);
                        ps.addBatch();
                    }
                    ps.executeBatch();
                }
                dbConnection.commit();
                for (PlayerSnapshot snap : snaps) {
                    if (snap.source() != null) snap.source().markSaved(snap.seq());
                }
            } catch (SQLException e) {
                try { dbConnection.rollback(); } catch (SQLException ignored) {}
                getLogger().severe("Save failed: " + e.getMessage());
            } finally {
                try { dbConnection.setAutoCommit(prevAuto); } catch (SQLException ignored) {}
            }
        }
    }

    private void saveAsync(PlayerGemData data) {
        if (data == null) return;
        PlayerSnapshot snap = data.snapshot(this);
        if (dbExecutor != null && !dbExecutor.isShutdown()) {
            dbExecutor.execute(() -> saveSnapshotsSync(List.of(snap)));
        } else {
            saveSnapshotsSync(List.of(snap));
        }
    }

    private void flushDirtySnapshotsAsync() {
        List<PlayerSnapshot> batch = new ArrayList<>();
        for (PlayerGemData data : playerCache.values()) {
            if (data.isDirty()) batch.add(data.snapshot(this));
        }
        if (batch.isEmpty()) return;
        if (dbExecutor != null && !dbExecutor.isShutdown()) {
            dbExecutor.execute(() -> saveSnapshotsSync(batch));
        } else {
            saveSnapshotsSync(batch);
        }
    }

    private void saveAllSync() {
        List<PlayerSnapshot> batch = new ArrayList<>();
        for (PlayerGemData data : playerCache.values()) {
            if (data.isDirty()) batch.add(data.snapshot(this));
        }
        saveSnapshotsSync(batch);
    }

    private void backupDatabase() {
        if (dbFile == null || backupDir == null || !dbFile.exists()) return;
        String stamp = new SimpleDateFormat("yyyyMMdd-HHmmss-SSS").format(new Date());
        File dest = new File(backupDir, "players-" + stamp + ".db");

        synchronized (dbLock) {
            if (dbConnection == null) return;
            if (dest.exists()) dest.delete();
            String escaped = dest.getAbsolutePath().replace("'", "''");
            try (Statement st = dbConnection.createStatement()) {
                st.execute("VACUUM INTO '" + escaped + "'");
            } catch (SQLException vacuumErr) {
                try (Statement st = dbConnection.createStatement()) {
                    st.execute("PRAGMA wal_checkpoint(TRUNCATE)");
                } catch (SQLException ignored) {}
                try {
                    Files.copy(dbFile.toPath(), dest.toPath(), StandardCopyOption.REPLACE_EXISTING);
                } catch (IOException ioErr) {
                    getLogger().warning("Backup failed: " + ioErr.getMessage());
                    return;
                }
            }
        }

        int max = Math.max(1, getConfig().getInt("storage.max-backups", 10));
        File[] files = backupDir.listFiles((d, n) -> n.endsWith(".db"));
        if (files != null && files.length > max) {
            Arrays.sort(files, Comparator.comparingLong(File::lastModified));
            for (int i = 0; i < files.length - max; i++) {
                files[i].delete();
            }
        }
    }

    private void closeDatabase() {
        synchronized (dbLock) {
            try {
                if (dbConnection != null && !dbConnection.isClosed()) {
                    dbConnection.close();
                }
            } catch (SQLException ignored) {}
            dbConnection = null;
        }
    }

    private PlayerGemData mapRow(ResultSet rs) throws SQLException {
        return new PlayerGemData(
            UUID.fromString(rs.getString("uuid")),
            rs.getString("username"),
            GemType.fromInput(rs.getString("gem")),
            rs.getInt("level"),
            rs.getLong("total_xp"),
            deserializeCooldowns(rs.getString("cooldowns")),
            rs.getInt("first_join_complete") == 1
        );
    }

    private String serializeCooldowns(Map<Integer, Long> map) {
        long now = System.currentTimeMillis();
        StringBuilder sb = new StringBuilder();
        for (var e : map.entrySet()) {
            if (e.getValue() > now) {
                if (!sb.isEmpty()) sb.append(";");
                sb.append(e.getKey()).append(":").append(e.getValue());
            }
        }
        return sb.toString();
    }

    private Map<Integer, Long> deserializeCooldowns(String raw) {
        Map<Integer, Long> map = new HashMap<>();
        if (raw == null || raw.isBlank()) return map;
        long now = System.currentTimeMillis();
        for (String part : raw.split(";")) {
            String[] kv = part.split(":");
            if (kv.length == 2) {
                try {
                    int slot = Integer.parseInt(kv[0]);
                    long exp = Long.parseLong(kv[1]);
                    if (exp > now) map.put(slot, exp);
                } catch (NumberFormatException ignored) {}
            }
        }
        return map;
    }

    // ==================== PROGRESSION, COOLDOWNS, HUD & GUIDEBOOK ====================

    private String gemIcon(GemType g) {
        return g.icon(getConfig().getBoolean("textures.custom-font-icons", true));
    }

    private String gemTag(GemType g) {
        return g.tag(getConfig().getBoolean("textures.custom-font-icons", true));
    }

    private long getThreshold(int level) {
        return getConfig().getLong("progression.levels." + Math.clamp(level, 1, 5), switch (level) {
            case 2 -> 500L;
            case 3 -> 1500L;
            case 4 -> 3500L;
            case 5 -> 7000L;
            default -> 0L;
        });
    }

    private int calculateLevel(long totalXp) {
        int lvl = 1;
        for (int i = 2; i <= 5; i++) {
            if (totalXp >= getThreshold(i)) lvl = i;
        }
        return lvl;
    }

    private void grantXp(Player player, long amount) {
        if (amount <= 0) return;
        PlayerGemData data = playerCache.get(player.getUniqueId());
        if (data == null || data.gem == null) return;

        int oldLevel = data.level;
        data.totalXp += amount;
        data.markDirty();

        int newLevel = calculateLevel(data.totalXp);
        if (newLevel > oldLevel) {
            data.level = newLevel;
            for (int lvl = oldLevel + 1; lvl <= newLevel; lvl++) {
                announceLevelUp(player, data, lvl);
            }
            saveAsync(data);
        }
        hudDirty.add(player.getUniqueId());
    }

    private void announceLevelUp(Player player, PlayerGemData data, int lvl) {
        String unlock = data.gem != null ? data.gem.getAbilityName(lvl) : "New Power";
        player.showTitle(Title.title(
            MINI.deserialize("<gold>LEVEL " + lvl + " REACHED!</gold>"),
            MINI.deserialize("<aqua>Unlocked: " + unlock + "</aqua>"),
            Title.Times.times(Duration.ofMillis(300), Duration.ofSeconds(2), Duration.ofMillis(500))
        ));
        player.playSound(player.getLocation(), Sound.ENTITY_PLAYER_LEVELUP, 1f, 1.15f);
        player.sendMessage(MINI.deserialize("<gold>[GemSMP]</gold> <green>Your " + gemTag(data.gem) + " <green>Gem reached Level " + lvl + "! Unlocked: <aqua>" + unlock + "</aqua></green>"));
    }

    private long getRemainingCooldown(PlayerGemData data, int slot) {
        long diff = data.cooldowns.getOrDefault(slot, 0L) - System.currentTimeMillis();
        return diff <= 0 ? 0 : (diff + 999L) / 1000L;
    }

    private void startCooldown(Player p, PlayerGemData data, int slot) {
        double secs = slot == 5
            ? getConfig().getDouble("cooldowns.ultimate-seconds", 120.0)
            : getConfig().getDouble("cooldowns.standard-seconds", 30.0);

        if ((data.gem == GemType.SOLAR && isDaytime(p.getWorld()))
            || (data.gem == GemType.LUNAR && !isDaytime(p.getWorld()))) {
            secs *= 0.95;
        }
        data.cooldowns.put(slot, System.currentTimeMillis() + Math.round(secs * 1000.0));
        data.markDirty();
        hudDirty.add(p.getUniqueId());
    }

    private boolean isDaytime(World w) {
        long t = w.getTime() % 24000L;
        return t < 12300L || t > 23850L;
    }

    private void tickHud() {
        if (!getConfig().getBoolean("hud.enabled", true)) return;
        for (Player p : Bukkit.getOnlinePlayers()) {
            PlayerGemData data = playerCache.get(p.getUniqueId());
            if (data == null || data.gem == null) continue;
            boolean hasCd = false;
            for (int i = 1; i <= 5; i++) {
                if (getRemainingCooldown(data, i) > 0) { hasCd = true; break; }
            }
            if (hasCd || hudDirty.remove(p.getUniqueId())) {
                renderHud(p, data);
            }
        }
    }

    private void renderHud(Player p, PlayerGemData data) {
        if (!getConfig().getBoolean("hud.enabled", true) || data.gem == null) return;
        hudDirty.remove(p.getUniqueId());
        StringBuilder sb = new StringBuilder();
        sb.append("<white>").append(gemIcon(data.gem)).append("</white> ")
          .append("<").append(data.gem.hex).append("><b>")
          .append(data.gem.displayName.toUpperCase()).append("</b></").append(data.gem.hex).append("> ")
          .append("<gray>Lv.").append(data.level).append("</gray> ");

        if (data.level >= 5) {
            sb.append("<gold>MAX</gold>");
        } else {
            sb.append("<yellow>").append(data.totalXp).append("/").append(getThreshold(data.level + 1)).append(" XP</yellow>");
        }
        sb.append(" <dark_gray>|</dark_gray> ");
        for (int slot = 1; slot <= 5; slot++) {
            if (slot > 1) sb.append(" ");
            String key = KEYS[slot - 1];
            if (!data.isUnlocked(slot)) {
                sb.append("<dark_gray>").append(key).append(":Lock</dark_gray>");
            } else {
                long rem = getRemainingCooldown(data, slot);
                if (rem > 0) {
                    sb.append("<red>").append(key).append(":").append(rem).append("s</red>");
                } else {
                    sb.append(slot == 5 ? "<gold><b>B:ULT</b></gold>" : "<green>" + key + ":Ready</green>");
                }
            }
        }
        String raw = sb.toString();
        String prev = lastHud.put(p.getUniqueId(), raw);
        boolean activeCd = false;
        for (int i = 1; i <= 5; i++) {
            if (getRemainingCooldown(data, i) > 0) { activeCd = true; break; }
        }
        if (!raw.equals(prev) || activeCd) {
            p.sendActionBar(MINI.deserialize(raw));
        }
    }

    private void giveGuidebook(Player p, PlayerGemData data) {
        ItemStack book = ItemStack.of(Material.WRITTEN_BOOK);
        BookMeta meta = (BookMeta) book.getItemMeta();
        meta.title(Component.text("Gem SMP Guidebook", NamedTextColor.GOLD));
        meta.author(Component.text("GemSMP Server", NamedTextColor.AQUA));
        meta.setGeneration(BookMeta.Generation.ORIGINAL);
        if (getConfig().getBoolean("textures.custom-guidebook-model", true)) {
            meta.setItemModel(new NamespacedKey("gemsmp", "guidebook"));
        }

        GemType g = data.gem;
        List<Component> pages = new ArrayList<>();
        pages.add(Component.text()
            .append(Component.text("Welcome to Gem SMP!\n\n", NamedTextColor.DARK_PURPLE, TextDecoration.BOLD))
            .append(Component.text("Your Gem: ", NamedTextColor.DARK_GRAY))
            .append(Component.text(g != null ? g.displayName : "None", g != null ? TextColor.fromHexString(g.hex) : NamedTextColor.GRAY, TextDecoration.BOLD))
            .append(Component.text(g != null ? "\n" + g.title + "\nStyle: " + g.style : "", NamedTextColor.DARK_GRAY))
            .build());
        if (g != null) {
            pages.add(Component.text()
                .append(Component.text("Passive\n", NamedTextColor.DARK_AQUA, TextDecoration.BOLD))
                .append(Component.text(g.passiveName + "\n" + g.passiveDesc + "\n\n", NamedTextColor.DARK_GRAY))
                .append(Component.text("Weakness\n", NamedTextColor.DARK_RED, TextDecoration.BOLD))
                .append(Component.text(g.weakness, NamedTextColor.DARK_GRAY))
                .build());
            pages.add(Component.text()
                .append(Component.text("Abilities 1-2\n\n", NamedTextColor.DARK_GREEN, TextDecoration.BOLD))
                .append(Component.text("[R] Lv.1 " + g.getAbilityName(1) + "\n" + g.getAbilityDesc(1) + "\n\n", NamedTextColor.DARK_GRAY))
                .append(Component.text("[F] Lv.2 " + g.getAbilityName(2) + "\n" + g.getAbilityDesc(2), NamedTextColor.DARK_GRAY))
                .build());
            pages.add(Component.text()
                .append(Component.text("Abilities 3-5\n\n", NamedTextColor.DARK_BLUE, TextDecoration.BOLD))
                .append(Component.text("[G] Lv.3 " + g.getAbilityName(3) + "\n" + g.getAbilityDesc(3) + "\n\n", NamedTextColor.DARK_GRAY))
                .append(Component.text("[V] Lv.4 " + g.getAbilityName(4) + "\n" + g.getAbilityDesc(4) + "\n\n", NamedTextColor.DARK_GRAY))
                .append(Component.text("[B] Lv.5 " + g.getAbilityName(5) + "\n" + g.getAbilityDesc(5), NamedTextColor.GOLD))
                .build());
        }
        pages.add(Component.text("Controls: R, F, G, V, B\nOr /gem cast <1-5>\n\nHard XP:\nLv1: 0\nLv2: 500\nLv3: 1500\nLv4: 3500\nLv5: 7000\n\nDeath keeps Gem, XP, Level & Cooldowns!", NamedTextColor.DARK_GRAY));
        meta.pages(pages);
        book.setItemMeta(meta);

        var left = p.getInventory().addItem(book);
        if (!left.isEmpty()) p.getWorld().dropItemNaturally(p.getLocation(), book);
    }

    // ==================== FABRIC MOD NETWORKING ====================

    @Override
    public void onPluginMessageReceived(@NotNull String channel, @NotNull Player player, byte @NotNull [] message) {
        if (!getConfig().getBoolean("enabled", true)) return;
        if (!channel.equals(getConfig().getString("network.channel", "gemsmp:ability"))) return;
        if (message.length < 2) return;

        long now = System.currentTimeMillis();
        long limit = getConfig().getLong("network.request-rate-limit-ms", 150L);
        Long prev = netRateLimit.get(player.getUniqueId());
        if (prev != null && (now - prev) < limit) return;
        netRateLimit.put(player.getUniqueId(), now);

        ByteBuffer buf = ByteBuffer.wrap(message);
        int proto = Byte.toUnsignedInt(buf.get());
        int slot = Byte.toUnsignedInt(buf.get());
        if (proto != getConfig().getInt("network.protocol-version", 1)) {
            player.sendMessage(MINI.deserialize("<gold>[GemSMP]</gold> <red>Client mod protocol mismatch. Update your mod or use /gem cast.</red>"));
            return;
        }
        if (slot >= 1 && slot <= 5) {
            tryCast(player, slot);
        }
    }

    // ==================== PASSIVES ====================

    private void reapplyPassives(Player p, PlayerGemData data) {
        clearAttributeModifiers(p);
        if (data == null || data.gem == null) return;
        switch (data.gem) {
            case TIDE -> p.addPotionEffect(new PotionEffect(PotionEffectType.WATER_BREATHING, 220, 0, true, false));
            case AQUA -> {
                if (p.isInWater()) {
                    p.addPotionEffect(new PotionEffect(PotionEffectType.DOLPHINS_GRACE, 120, 0, true, false));
                }
            }
            case METAL -> {
                AttributeInstance kb = p.getAttribute(Attribute.KNOCKBACK_RESISTANCE);
                if (kb != null) {
                    kb.addTransientModifier(new AttributeModifier(kbModifierKey, 0.45, AttributeModifier.Operation.ADD_NUMBER));
                }
            }
            case SHADOW -> setDynamicSpeed(p, p.getLocation().getBlock().getLightLevel() <= 7 ? 0.10 : 0.0);
            case SOLAR -> setDynamicSpeed(p, isDaytime(p.getWorld()) ? 0.05 : 0.0);
            case LUNAR -> setDynamicSpeed(p, !isDaytime(p.getWorld()) ? 0.05 : 0.0);
            case NATURE -> {
                String n = p.getLocation().clone().add(0, -1, 0).getBlock().getType().name();
                setDynamicSpeed(p, (n.contains("GRASS") || n.contains("DIRT") || n.contains("LEAVES") || n.contains("MOSS")) ? 0.08 : 0.0);
            }
            default -> {}
        }
    }

    private void clearAttributeModifiers(Player p) {
        AttributeInstance sp = p.getAttribute(Attribute.MOVEMENT_SPEED);
        if (sp != null) sp.removeModifier(speedModifierKey);
        AttributeInstance kb = p.getAttribute(Attribute.KNOCKBACK_RESISTANCE);
        if (kb != null) kb.removeModifier(kbModifierKey);
    }

    private void tickPassives() {
        long now = System.currentTimeMillis();
        for (Player p : Bukkit.getOnlinePlayers()) {
            if (p.isDead() || p.getGameMode() == GameMode.SPECTATOR) continue;
            PlayerGemData data = playerCache.get(p.getUniqueId());
            if (data == null || data.gem == null) continue;
            switch (data.gem) {
                case TIDE -> p.addPotionEffect(new PotionEffect(PotionEffectType.WATER_BREATHING, 120, 0, true, false));
                case AQUA -> {
                    if (p.isInWater()) p.addPotionEffect(new PotionEffect(PotionEffectType.DOLPHINS_GRACE, 80, 0, true, false));
                }
                case BLOOM -> {
                    Long hit = lastCombatAt.get(p.getUniqueId());
                    if (hit == null || (now - hit) > 6000L) {
                        healEntity(p, 1.0);
                    }
                }
                case SHADOW -> setDynamicSpeed(p, p.getLocation().getBlock().getLightLevel() <= 7 ? 0.10 : 0.0);
                case SOLAR -> setDynamicSpeed(p, isDaytime(p.getWorld()) ? 0.05 : 0.0);
                case LUNAR -> setDynamicSpeed(p, !isDaytime(p.getWorld()) ? 0.05 : 0.0);
                case NATURE -> {
                    String n = p.getLocation().clone().add(0, -1, 0).getBlock().getType().name();
                    setDynamicSpeed(p, (n.contains("GRASS") || n.contains("DIRT") || n.contains("LEAVES") || n.contains("MOSS")) ? 0.08 : 0.0);
                }
                case PRISM, STORM -> {
                    for (Entity e : p.getNearbyEntities(18, 18, 18)) {
                        if (e instanceof Monster m && !m.isDead()) {
                            m.addPotionEffect(new PotionEffect(PotionEffectType.GLOWING, 45, 0, true, false));
                        }
                    }
                }
                case SPIRIT -> {
                    if (!isInsideSpawnProtection(p.getLocation())) {
                        for (Entity e : p.getNearbyEntities(18, 18, 18)) {
                            if (e instanceof Player o && !o.getUniqueId().equals(p.getUniqueId())
                                && o.getGameMode() != GameMode.SPECTATOR && !o.isDead()) {
                                o.addPotionEffect(new PotionEffect(PotionEffectType.GLOWING, 35, 0, true, false));
                            }
                        }
                    }
                }
                case ECHO -> {
                    for (Entity e : p.getNearbyEntities(12, 12, 12)) {
                        if (e instanceof LivingEntity l && !(l instanceof ArmorStand)
                            && !l.getUniqueId().equals(p.getUniqueId()) && !l.isDead()
                            && l.getVelocity().lengthSquared() > 0.01) {
                            l.addPotionEffect(new PotionEffect(PotionEffectType.GLOWING, 30, 0, true, false));
                        }
                    }
                }
                default -> {}
            }
        }
    }

    private void setDynamicSpeed(Player p, double scalar) {
        AttributeInstance sp = p.getAttribute(Attribute.MOVEMENT_SPEED);
        if (sp == null) return;
        sp.removeModifier(speedModifierKey);
        if (scalar > 0.0) {
            sp.addTransientModifier(new AttributeModifier(speedModifierKey, scalar, AttributeModifier.Operation.MULTIPLY_SCALAR_1));
        }
                    }
// ==================== ABILITY VALIDATION & EXECUTION (ALL 100 ACTIVE POWERS) ====================

    private void tryCast(Player p, int slot) {
        if (!getConfig().getBoolean("enabled", true)) return;
        if (p.isDead() || p.getGameMode() == GameMode.SPECTATOR) {
            p.sendMessage(MINI.deserialize("<gold>[GemSMP]</gold> <red>You cannot use abilities right now.</red>"));
            return;
        }
        PlayerGemData data = playerCache.get(p.getUniqueId());
        if (data == null || data.gem == null) {
            p.sendMessage(MINI.deserialize("<gold>[GemSMP]</gold> <red>You do not have a gem assigned.</red>"));
            return;
        }
        if (!data.isUnlocked(slot)) {
            p.sendMessage(MINI.deserialize("<gold>[GemSMP]</gold> <red>Ability unlocks at Level " + slot + ".</red>"));
            return;
        }
        long cd = getRemainingCooldown(data, slot);
        if (cd > 0) {
            p.sendMessage(MINI.deserialize("<gold>[GemSMP]</gold> <red>" + data.gem.getAbilityName(slot) + " is on cooldown (" + cd + "s).</red>"));
            return;
        }
        if (getConfig().getBoolean("pvp.respect-spawn-protection", true) && isInsideSpawnProtection(p.getLocation())) {
            p.sendMessage(MINI.deserialize("<gold>[GemSMP]</gold> <red>Abilities are disabled inside spawn protection.</red>"));
            return;
        }
        if (executeAbility(p, data.gem, slot)) {
            startCooldown(p, data, slot);
            renderHud(p, data);
        }
    }

    private boolean executeAbility(Player p, GemType gem, int slot) {
        double projDmg = getConfig().getDouble("abilities.base-projectile-damage", 6.0);
        double areaDmg = getConfig().getDouble("abilities.base-area-damage", 7.0);
        double ultDmg = getConfig().getDouble("abilities.base-ultimate-damage", 10.0);
        double range = getConfig().getDouble("abilities.projectile-range", 24.0);
        double radius = getConfig().getDouble("abilities.area-radius", 6.5);
        long stdMs = getConfig().getLong("durations.standard-seconds", 6L) * 1000L;
        long ultMs = getConfig().getLong("durations.ultimate-seconds", 8L) * 1000L;
        Particle.DustOptions dust = new Particle.DustOptions(gem.color, 1.3f);

        switch (gem) {
            case EMBER -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_BLAZE_SHOOT, 1f, 1.2f);
                        launchProj(p, Particle.FLAME, dust, 1.3, range, 1.2, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.FLAME, loc, 16, 0.3, 0.3, 0.3, 0.05);
                            if (t != null) {
                                damageTarget(p, t, projDmg);
                                t.setFireTicks(Math.max(t.getFireTicks(), 80));
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ITEM_FIRECHARGE_USE, 1f, 1.1f);
                        safeDash(p, 1.35, 10, l -> {
                            l.getWorld().spawnParticle(Particle.FLAME, l, 10, 0.25, 0.2, 0.25, 0.02);
                            for (LivingEntity e : nearbyTargets(p, l, 1.8)) e.setFireTicks(Math.max(e.getFireTicks(), 60));
                        }, (l, hits) -> hits.forEach(e -> damageTarget(p, e, 2.5)));
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_FIRE_AMBIENT, 1f, 1f);
                        spawnRing(p.getLocation(), 1.3, 18, Particle.FLAME, dust);
                        shields.put(p.getUniqueId(), new ShieldState(0.30, 0.30, 0, true, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_GENERIC_EXPLODE, 0.9f, 1.1f);
                        p.getWorld().spawnParticle(Particle.EXPLOSION, p.getLocation(), 4, 1.5, 0.4, 1.5, 0);
                        spawnRing(p.getLocation(), radius, 36, Particle.FLAME, dust);
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), radius)) {
                            damageTarget(p, e, areaDmg);
                            e.setFireTicks(Math.max(e.getFireTicks(), 100));
                            e.setVelocity(safeDirBetween(p.getLocation(), e.getLocation()).multiply(0.8).setY(0.35));
                        }
                    }
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_ENDER_DRAGON_GROWL, 0.7f, 1.4f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.EMBER, System.currentTimeMillis() + ultMs));
                        int ticks = (int) (ultMs / 50);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.FIRE_RESISTANCE, ticks, 0));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.STRENGTH, ticks, 0));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.JUMP_BOOST, ticks, 1));
                        launchProj(p, Particle.FLAME, dust, 1.4, range, 1.5, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.EXPLOSION, loc, 3, 0.5, 0.5, 0.5, 0);
                            for (LivingEntity e : nearbyTargets(p, loc, 4.5)) {
                                damageTarget(p, e, ultDmg);
                                e.setFireTicks(Math.max(e.getFireTicks(), 120));
                            }
                        });
                    }
                }
            }
            case TIDE -> {
                double m = hasUlt(p.getUniqueId(), GemType.TIDE) ? 1.3 : 1.0;
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_PLAYER_SPLASH, 1f, 1.2f);
                        launchProj(p, Particle.SPLASH, dust, 1.25, range, 1.2, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.BUBBLE_POP, loc, 18, 0.4, 0.4, 0.4, 0.1);
                            if (t != null) {
                                damageTarget(p, t, projDmg * m);
                                t.setVelocity(t.getVelocity().add(loc.getDirection().setY(0.3).normalize().multiply(1.1)));
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ITEM_TRIDENT_RIPTIDE_1, 1f, 1.1f);
                        safeDash(p, p.isInWater() ? 1.6 : 1.25, 10, l -> l.getWorld().spawnParticle(Particle.SPLASH, l, 12, 0.3, 0.3, 0.3, 0.05), null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_BUBBLE_COLUMN_WHIRLPOOL_AMBIENT, 1f, 1.1f);
                        p.setFireTicks(0);
                        spawnRing(p.getLocation(), 1.3, 20, Particle.BUBBLE_POP, dust);
                        shields.put(p.getUniqueId(), new ShieldState(0.35, 0.40, 0, false, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_DROWNED_SWIM, 1f, 0.8f);
                        Vector dir = safeHorizDir(p);
                        Vector side = new Vector(-dir.getZ(), 0, dir.getX());
                        Location origin = p.getLocation().clone().add(dir.clone().multiply(1.5));
                        new BukkitRunnable() {
                            int step = 0;
                            @Override public void run() {
                                if (step >= 12 || !p.isOnline() || p.isDead() || !p.getWorld().equals(origin.getWorld())) {
                                    cancel();
                                    return;
                                }
                                Location c = origin.clone().add(dir.clone().multiply(step * 1.1));
                                for (double w = -3; w <= 3; w += 1) {
                                    Location pt = c.clone().add(side.clone().multiply(w)).add(0, 0.8, 0);
                                    pt.getWorld().spawnParticle(Particle.SPLASH, pt, 8, 0.2, 0.5, 0.2, 0.05);
                                }
                                for (LivingEntity e : nearbyTargets(p, c, 3.2)) {
                                    damageTarget(p, e, areaDmg * 0.6 * m);
                                    e.setVelocity(dir.clone().multiply(0.9).setY(0.3));
                                }
                                step++;
                            }
                        }.runTaskTimer(this, 0L, 2L);
                    }
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_CONDUIT_ACTIVATE, 1f, 1.1f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.TIDE, System.currentTimeMillis() + ultMs));
                        int ticks = (int) (ultMs / 50);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.RESISTANCE, ticks, 0));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.DOLPHINS_GRACE, ticks, 1));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.WATER_BREATHING, ticks, 0));
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), radius)) damageTarget(p, e, ultDmg * 0.7);
                    }
                }
            }
            case GALE -> {
                double m = hasUlt(p.getUniqueId(), GemType.GALE) ? 1.35 : 1.0;
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_PHANTOM_FLAP, 1f, 1.4f);
                        Vector look = p.getLocation().getDirection().normalize();
                        Location front = p.getEyeLocation().add(look.clone().multiply(2.0));
                        front.getWorld().spawnParticle(Particle.CLOUD, front, 20, 1.2, 0.7, 1.2, 0.08);
                        for (LivingEntity e : nearbyTargets(p, front, 4.5)) {
                            damageTarget(p, e, projDmg * 0.85 * m);
                            e.setVelocity(look.clone().multiply(1.3).setY(0.45));
                        }
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_ENDER_DRAGON_FLAP, 0.8f, 1.5f);
                        safeDash(p, 1.45, 10, l -> l.getWorld().spawnParticle(Particle.CLOUD, l, 6, 0.2, 0.2, 0.2, 0.02), null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_WOOL_PLACE, 1f, 1.5f);
                        spawnRing(p.getLocation(), 1.4, 20, Particle.CLOUD, dust);
                        shields.put(p.getUniqueId(), new ShieldState(0.25, 0.65, 0, false, false, false, false, false, true, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_PHANTOM_SWOOP, 1f, 1.2f);
                        Vector dir = safeHorizDir(p);
                        Location pos = p.getLocation().clone().add(dir.clone().multiply(2));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= 40 || !p.isOnline() || p.isDead() || !p.getWorld().equals(pos.getWorld())) {
                                    cancel();
                                    return;
                                }
                                pos.add(dir.clone().multiply(0.35));
                                for (double y = 0; y < 3; y += 0.7) spawnRing(pos.clone().add(0, y, 0), 1.5 + y * 0.3, 12, Particle.CLOUD, dust);
                                if (ticks % 8 == 0) {
                                    for (LivingEntity e : nearbyTargets(p, pos, 4.0)) {
                                        damageTarget(p, e, 2.5 * m);
                                        e.setVelocity(safeDirBetween(e.getLocation(), pos).multiply(0.45).setY(0.25));
                                    }
                                }
                                ticks += 4;
                            }
                        }.runTaskTimer(this, 0L, 4L);
                    }
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.ITEM_ELYTRA_FLYING, 1f, 1.3f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.GALE, System.currentTimeMillis() + ultMs));
                        int ticks = (int) (ultMs / 50);
                        p.setVelocity(p.getVelocity().setY(0.9));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.SLOW_FALLING, ticks, 0));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.JUMP_BOOST, ticks, 2));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.SPEED, ticks, 1));
                    }
                }
            }
            case TERRA -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_STONE_BREAK, 1f, 0.7f);
                        spawnRing(p.getLocation(), 4.5, 28, Particle.DUST, dust);
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), 4.5)) {
                            damageTarget(p, e, projDmg);
                            e.setVelocity(e.getVelocity().setY(0.35));
                        }
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_IRON_GOLEM_ATTACK, 1f, 0.8f);
                        p.setVelocity(p.getLocation().getDirection().normalize().multiply(0.9).setY(0.95));
                        p.setFallDistance(-6f);
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                ticks += 2;
                                if (!p.isOnline() || p.isDead() || ticks > 50) { cancel(); return; }
                                if (ticks > 8 && ((Entity) p).isOnGround()) {
                                    p.getWorld().playSound(p.getLocation(), Sound.ENTITY_GENERIC_EXPLODE, 0.7f, 0.8f);
                                    spawnRing(p.getLocation(), 4.0, 24, Particle.DUST, dust);
                                    for (LivingEntity e : nearbyTargets(p, p.getLocation(), 4.0)) damageTarget(p, e, 5.5);
                                    cancel();
                                }
                            }
                        }.runTaskTimer(this, 4L, 2L);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_ANVIL_PLACE, 0.8f, 0.8f);
                        spawnRing(p.getLocation(), 1.3, 18, Particle.DUST, dust);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.RESISTANCE, (int) (stdMs / 50), 0));
                        shields.put(p.getUniqueId(), new ShieldState(0.40, 0.40, 0, false, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> new BukkitRunnable() {
                        int wave = 0;
                        @Override public void run() {
                            if (wave >= 3 || !p.isOnline() || p.isDead()) { cancel(); return; }
                            Location c = p.getLocation();
                            c.getWorld().playSound(c, Sound.ENTITY_RAVAGER_ROAR, 0.6f, 0.7f);
                            spawnRing(c, radius, 36, Particle.DUST, dust);
                            for (LivingEntity e : nearbyTargets(p, c, radius)) {
                                damageTarget(p, e, areaDmg * 0.55);
                                e.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 40, 1));
                            }
                            wave++;
                        }
                    }.runTaskTimer(this, 0L, 20L);
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_IRON_GOLEM_REPAIR, 1f, 0.7f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.TERRA, System.currentTimeMillis() + ultMs));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.RESISTANCE, (int) (ultMs / 50), 1));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (ultMs / 50) || !p.isOnline() || p.isDead()) { cancel(); return; }
                                spawnRing(p.getLocation(), 4.5, 24, Particle.DUST, dust);
                                for (LivingEntity e : nearbyTargets(p, p.getLocation(), 4.5)) {
                                    damageTarget(p, e, 3.5);
                                    e.setVelocity(safeDirBetween(p.getLocation(), e.getLocation()).multiply(0.7).setY(0.3));
                                }
                                ticks += 30;
                            }
                        }.runTaskTimer(this, 0L, 30L);
                    }
                }
            }
            case FROST -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_GLASS_BREAK, 1f, 1.5f);
                        launchProj(p, Particle.SNOWFLAKE, dust, 1.35, range, 1.1, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.SNOWFLAKE, loc, 14, 0.25, 0.25, 0.25, 0.04);
                            if (t != null) {
                                damageTarget(p, t, projDmg);
                                t.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 60, 1));
                                t.setFreezeTicks(Math.min(t.getMaxFreezeTicks(), t.getFreezeTicks() + 90));
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_SNOW_BREAK, 1f, 1.2f);
                        safeDash(p, 1.25, 10, l -> {
                            l.getWorld().spawnParticle(Particle.SNOWFLAKE, l, 10, 0.3, 0.1, 0.3, 0.02);
                            for (LivingEntity e : nearbyTargets(p, l, 2.0)) e.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 50, 1));
                        }, null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_GLASS_PLACE, 1f, 1.4f);
                        spawnRing(p.getLocation(), 1.3, 20, Particle.SNOWFLAKE, dust);
                        shields.put(p.getUniqueId(), new ShieldState(0.35, 0.35, 0, false, true, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        Location zone = p.getLocation().clone();
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (stdMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(zone.getWorld())) {
                                    cancel();
                                    return;
                                }
                                zone.getWorld().spawnParticle(Particle.SNOWFLAKE, zone.clone().add(0, 1.8, 0), 35, radius * 0.6, 1.2, radius * 0.6, 0.02);
                                for (LivingEntity e : nearbyTargets(p, zone, radius)) {
                                    damageTarget(p, e, 2.0);
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 35, 1));
                                    e.setFreezeTicks(Math.min(e.getMaxFreezeTicks(), e.getFreezeTicks() + 40));
                                }
                                ticks += 20;
                            }
                        }.runTaskTimer(this, 0L, 20L);
                    }
                    case 5 -> {
                        Location dome = p.getLocation().clone();
                        dome.getWorld().playSound(dome, Sound.ENTITY_WITHER_SPAWN, 0.6f, 1.8f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.FROST, System.currentTimeMillis() + ultMs));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (ultMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(dome.getWorld())) {
                                    cancel();
                                    return;
                                }
                                spawnRing(dome, radius + 1.5, 40, Particle.SNOWFLAKE, dust);
                                for (LivingEntity e : nearbyTargets(p, dome, radius + 1.5)) {
                                    damageTarget(p, e, 2.5);
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 40, 3));
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.MINING_FATIGUE, 40, 1));
                                    e.setFreezeTicks(Math.min(e.getMaxFreezeTicks(), e.getFreezeTicks() + 60));
                                }
                                ticks += 20;
                            }
                        }.runTaskTimer(this, 0L, 20L);
                    }
                }
            }
            case VOLT -> {
                double m = hasUlt(p.getUniqueId(), GemType.VOLT) ? 1.3 : 1.0;
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_LIGHTNING_BOLT_IMPACT, 0.7f, 1.8f);
                        launchProj(p, Particle.DUST, dust, 1.8, range, 1.1, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.ELECTRIC_SPARK, loc, 16, 0.3, 0.3, 0.3, 0.1);
                            if (t != null) {
                                damageTarget(p, t, projDmg * m);
                                for (LivingEntity near : nearbyTargets(p, t.getLocation(), 4.0)) {
                                    if (!near.getUniqueId().equals(t.getUniqueId())) {
                                        damageTarget(p, near, projDmg * 0.45 * m);
                                        break;
                                    }
                                }
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_LIGHTNING_BOLT_THUNDER, 0.5f, 1.9f);
                        Location s = p.getLocation().clone();
                        Location d = safeTeleport(p, 8.5);
                        p.teleport(d);
                        p.setFallDistance(0f);
                        s.getWorld().spawnParticle(Particle.ELECTRIC_SPARK, s.add(0, 1, 0), 18, 0.3, 0.5, 0.3, 0.1);
                        d.getWorld().spawnParticle(Particle.ELECTRIC_SPARK, d.clone().add(0, 1, 0), 18, 0.3, 0.5, 0.3, 0.1);
                        for (LivingEntity e : nearbyTargets(p, d, 2.8)) damageTarget(p, e, 3.5 * m);
                    }
                    case 3 -> {
                        Location c = p.getLocation().clone();
                        c.getWorld().playSound(c, Sound.BLOCK_RESPAWN_ANCHOR_CHARGE, 0.8f, 1.6f);
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (stdMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(c.getWorld())) {
                                    cancel();
                                    return;
                                }
                                spawnRing(c, 4.5, 28, Particle.DUST, dust);
                                for (LivingEntity e : nearbyTargets(p, c, 5.0)) {
                                    if (e.getLocation().distance(c) >= 3.2) {
                                        e.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 25, 2));
                                        damageTarget(p, e, 1.5 * m);
                                    }
                                }
                                ticks += 15;
                            }
                        }.runTaskTimer(this, 0L, 15L);
                    }
                    case 4 -> {
                        Location target = targetPoint(p, 16.0);
                        new BukkitRunnable() {
                            int strikes = 0;
                            @Override public void run() {
                                if (strikes >= 3 || !p.isOnline() || p.isDead() || !p.getWorld().equals(target.getWorld())) {
                                    cancel();
                                    return;
                                }
                                Location st = target.clone().add((Math.random() - 0.5) * 4, 0, (Math.random() - 0.5) * 4);
                                st.getWorld().strikeLightningEffect(st);
                                for (LivingEntity e : nearbyTargets(p, st, 4.0)) damageTarget(p, e, areaDmg * 0.65 * m);
                                strikes++;
                            }
                        }.runTaskTimer(this, 0L, 18L);
                    }
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_LIGHTNING_BOLT_THUNDER, 1f, 1.5f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.VOLT, System.currentTimeMillis() + ultMs));
                        int ticks = (int) (ultMs / 50);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.SPEED, ticks, 2));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.HASTE, ticks, 1));
                        spawnRing(p.getLocation(), 4.5, 32, Particle.ELECTRIC_SPARK, dust);
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), 4.5)) damageTarget(p, e, ultDmg * 0.75);
                    }
                }
            }
            case BLOOM -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_AZALEA_LEAVES_BREAK, 1f, 1.4f);
                        Vector base = p.getEyeLocation().getDirection().normalize();
                        for (double deg : new double[]{-10.0, 0.0, 10.0}) {
                            launchProj(p, p.getEyeLocation(), base.clone().rotateAroundY(Math.toRadians(deg)), Particle.CHERRY_LEAVES, dust, 1.2, range * 0.75, 1.0, (loc, t) -> {
                                if (t != null) damageTarget(p, t, projDmg * 0.45);
                            });
                        }
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_GRASS_STEP, 1f, 1.3f);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.REGENERATION, 50, 0));
                        safeDash(p, 1.25, 10, l -> l.getWorld().spawnParticle(Particle.CHERRY_LEAVES, l, 8, 0.3, 0.3, 0.3, 0.02), null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_FLOWERING_AZALEA_PLACE, 1f, 1.2f);
                        shields.put(p.getUniqueId(), new ShieldState(0.30, 0.30, 0, false, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                        long exp = System.currentTimeMillis() + stdMs;
                        bloomHealExpiry.put(p.getUniqueId(), exp);
                        new BukkitRunnable() {
                            @Override public void run() {
                                Long active = bloomHealExpiry.get(p.getUniqueId());
                                if (!p.isOnline() || p.isDead() || active == null || active != exp || System.currentTimeMillis() > exp) {
                                    cancel();
                                    return;
                                }
                                healEntity(p, 2.0);
                                spawnRing(p.getLocation(), 1.2, 16, Particle.CHERRY_LEAVES, dust);
                            }
                        }.runTaskTimer(this, 20L, 40L);
                    }
                    case 4 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_ARROW_HIT, 1f, 0.8f);
                        spawnRing(p.getLocation(), radius, 32, Particle.DUST, dust);
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), radius)) {
                            damageTarget(p, e, areaDmg * 0.85);
                            e.addPotionEffect(new PotionEffect(PotionEffectType.WEAKNESS, 60, 0));
                        }
                    }
                    case 5 -> {
                        Location garden = p.getLocation().clone();
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.BLOOM, System.currentTimeMillis() + ultMs));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (ultMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(garden.getWorld())) {
                                    cancel();
                                    return;
                                }
                                spawnRing(garden, radius + 1, 36, Particle.CHERRY_LEAVES, dust);
                                for (Player ally : garden.getWorld().getPlayers()) {
                                    if (ally.getLocation().distance(garden) <= radius + 1 && isAlly(p, ally)) {
                                        healEntity(ally, 2.0);
                                    }
                                }
                                for (LivingEntity e : nearbyTargets(p, garden, radius + 1)) {
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 35, 0));
                                }
                                ticks += 30;
                            }
                        }.runTaskTimer(this, 0L, 30L);
                    }
                }
            }
            case SHADOW -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_WITHER_SHOOT, 0.7f, 1.3f);
                        launchProj(p, Particle.SMOKE, dust, 1.35, range, 1.1, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.LARGE_SMOKE, loc, 12, 0.3, 0.3, 0.3, 0.03);
                            if (t != null) {
                                damageTarget(p, t, projDmg);
                                t.addPotionEffect(new PotionEffect(PotionEffectType.BLINDNESS, 40, 0));
                                t.addPotionEffect(new PotionEffect(PotionEffectType.DARKNESS, 60, 0));
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_ENDERMAN_TELEPORT, 0.9f, 0.9f);
                        Location o = p.getLocation().clone();
                        Location dest = safeTeleport(p, 10.0);
                        o.getWorld().spawnParticle(Particle.LARGE_SMOKE, o.add(0, 1, 0), 16, 0.3, 0.5, 0.3, 0.02);
                        p.teleport(dest);
                        p.setFallDistance(0f);
                        dest.getWorld().spawnParticle(Particle.LARGE_SMOKE, dest.clone().add(0, 1, 0), 16, 0.3, 0.5, 0.3, 0.02);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_ILLUSIONER_MIRROR_MOVE, 1f, 0.8f);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.INVISIBILITY, 60, 0, true, false));
                        shields.put(p.getUniqueId(), new ShieldState(0.30, 0.30, 0, false, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        Location zone = p.getLocation().clone();
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (stdMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(zone.getWorld())) {
                                    cancel();
                                    return;
                                }
                                zone.getWorld().spawnParticle(Particle.LARGE_SMOKE, zone.clone().add(0, 1, 0), 28, radius * 0.5, 0.8, radius * 0.5, 0.01);
                                for (LivingEntity e : nearbyTargets(p, zone, radius)) {
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.DARKNESS, 45, 0));
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 40, 0));
                                }
                                ticks += 20;
                            }
                        }.runTaskTimer(this, 0L, 20L);
                    }
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_PHANTOM_AMBIENT, 1f, 0.9f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.SHADOW, System.currentTimeMillis() + ultMs));
                        int ticks = (int) (ultMs / 50);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.SPEED, ticks, 1));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.INVISIBILITY, ticks, 0, true, false));
                        shields.put(p.getUniqueId(), new ShieldState(0.35, 0.35, 0, false, false, false, false, false, false, System.currentTimeMillis() + ultMs));
                    }
                }
            }
            case PRISM -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_AMETHYST_BLOCK_CHIME, 1f, 1.8f);
                        Location eye = p.getEyeLocation();
                        Vector step = eye.getDirection().normalize().multiply(0.6);
                        Set<UUID> hits = new HashSet<>();
                        for (int i = 1; i <= 36 && hits.size() < 2; i++) {
                            Location pt = eye.clone().add(step.clone().multiply(i));
                            if (pt.getBlock().getType().isSolid()) break;
                            pt.getWorld().spawnParticle(Particle.DUST, pt, 2, 0.05, 0.05, 0.05, 0, dust);
                            for (LivingEntity e : nearbyTargets(p, pt, 1.1)) {
                                if (hits.add(e.getUniqueId())) {
                                    damageTarget(p, e, projDmg);
                                    if (hits.size() >= 2) break;
                                }
                            }
                        }
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_ILLUSIONER_CAST_SPELL, 1f, 1.5f);
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), 3.5)) e.addPotionEffect(new PotionEffect(PotionEffectType.BLINDNESS, 35, 0));
                        safeDash(p, 1.45, 8, l -> l.getWorld().spawnParticle(Particle.END_ROD, l, 8, 0.2, 0.3, 0.2, 0.02), null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_GLASS_PLACE, 1f, 1.7f);
                        spawnRing(p.getLocation(), 1.4, 24, Particle.DUST, dust);
                        shields.put(p.getUniqueId(), new ShieldState(0.35, 0.35, 0.25, false, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_FIREWORK_ROCKET_BLAST, 1f, 1.4f);
                        for (int i = 0; i < 8; i++) {
                            double a = (2 * Math.PI * i) / 8;
                            launchProj(p, p.getEyeLocation(), new Vector(Math.cos(a), 0.05, Math.sin(a)), Particle.DUST, dust, 1.2, 12.0, 1.1, (loc, t) -> {
                                if (t != null) damageTarget(p, t, areaDmg * 0.75);
                            });
                        }
                    }
                    case 5 -> {
                        Location dome = p.getLocation().clone();
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.PRISM, System.currentTimeMillis() + ultMs));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (ultMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(dome.getWorld())) {
                                    cancel();
                                    return;
                                }
                                spawnRing(dome, radius + 1, 36, Particle.END_ROD, dust);
                                for (Player ally : dome.getWorld().getPlayers()) {
                                    if (!ally.isDead() && ally.getLocation().distance(dome) <= radius + 1 && isAlly(p, ally)) {
                                        ally.addPotionEffect(new PotionEffect(PotionEffectType.RESISTANCE, 30, 1, true, false));
                                    }
                                }
                                for (LivingEntity e : nearbyTargets(p, dome, 14.0)) e.addPotionEffect(new PotionEffect(PotionEffectType.GLOWING, 40, 0));
                                ticks += 20;
                            }
                        }.runTaskTimer(this, 0L, 20L);
                    }
                }
            }
            case SOLAR -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_BLAZE_SHOOT, 1f, 1.5f);
                        launchProj(p, Particle.DUST, dust, 1.35, range, 1.2, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.FLAME, loc, 20, 0.5, 0.5, 0.5, 0.06);
                            for (LivingEntity e : nearbyTargets(p, loc, 2.8)) {
                                damageTarget(p, e, projDmg);
                                e.setFireTicks(Math.max(e.getFireTicks(), 60));
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ITEM_FIRECHARGE_USE, 1f, 1.4f);
                        p.removePotionEffect(PotionEffectType.SLOWNESS);
                        p.removePotionEffect(PotionEffectType.DARKNESS);
                        safeDash(p, 1.35, 10, l -> l.getWorld().spawnParticle(Particle.DUST, l, 10, 0.3, 0.3, 0.3, 0, dust), null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_BEACON_ACTIVATE, 0.8f, 1.4f);
                        spawnRing(p.getLocation(), 1.4, 20, Particle.DUST, dust);
                        shields.put(p.getUniqueId(), new ShieldState(0.35, 0.35, 0, true, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_GENERIC_EXPLODE, 0.8f, 1.4f);
                        spawnRing(p.getLocation(), radius, 36, Particle.DUST, dust);
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), radius)) {
                            damageTarget(p, e, areaDmg);
                            e.setFireTicks(Math.max(e.getFireTicks(), 70));
                            e.addPotionEffect(new PotionEffect(PotionEffectType.BLINDNESS, 35, 0));
                        }
                    }
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_WITHER_SPAWN, 0.7f, 1.5f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.SOLAR, System.currentTimeMillis() + ultMs));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.FIRE_RESISTANCE, (int) (ultMs / 50), 0));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.STRENGTH, (int) (ultMs / 50), 0));
                        Location c = p.getLocation().clone();
                        new BukkitRunnable() {
                            double r = 1.5;
                            @Override public void run() {
                                if (r > 7.5 || !p.isOnline() || !p.getWorld().equals(c.getWorld())) { cancel(); return; }
                                spawnRing(c, r, 32, Particle.FLAME, dust);
                                r += 1.5;
                            }
                        }.runTaskTimer(this, 0L, 2L);
                        for (LivingEntity e : nearbyTargets(p, c, 7.5)) {
                            damageTarget(p, e, ultDmg);
                            e.setFireTicks(Math.max(e.getFireTicks(), 100));
                        }
                    }
                }
                    }
                case LUNAR -> {
                double m = hasUlt(p.getUniqueId(), GemType.LUNAR) ? 1.25 : 1.0;
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_ALLAY_AMBIENT_WITHOUT_ITEM, 1f, 1.5f);
                        launchProj(p, Particle.DUST, dust, 1.3, range, 1.3, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.END_ROD, loc, 12, 0.3, 0.3, 0.3, 0.04);
                            if (t != null) {
                                damageTarget(p, t, projDmg * m);
                                t.addPotionEffect(new PotionEffect(PotionEffectType.GLOWING, 60, 0));
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_ENDERMAN_TELEPORT, 0.8f, 1.5f);
                        Location o = p.getLocation().clone();
                        Location d = safeTeleport(p, 9.0);
                        o.getWorld().spawnParticle(Particle.END_ROD, o.add(0, 1, 0), 16, 0.3, 0.5, 0.3, 0.03);
                        p.teleport(d);
                        p.setFallDistance(0f);
                        d.getWorld().spawnParticle(Particle.END_ROD, d.clone().add(0, 1, 0), 16, 0.3, 0.5, 0.3, 0.03);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_AMETHYST_BLOCK_CHIME, 1f, 1.3f);
                        p.removePotionEffect(PotionEffectType.POISON);
                        p.removePotionEffect(PotionEffectType.SLOWNESS);
                        p.removePotionEffect(PotionEffectType.WEAKNESS);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.NIGHT_VISION, (int) (stdMs / 50), 0, true, false));
                        shields.put(p.getUniqueId(), new ShieldState(0.35, 0.35, 0, false, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        Location st = targetPoint(p, 16.0);
                        spawnRing(st, 4.5, 28, Particle.DUST, dust);
                        Bukkit.getScheduler().runTaskLater(this, () -> {
                            if (!p.isOnline() || p.isDead() || !p.getWorld().equals(st.getWorld())) return;
                            st.getWorld().playSound(st, Sound.ENTITY_GENERIC_EXPLODE, 0.8f, 1.5f);
                            st.getWorld().spawnParticle(Particle.END_ROD, st.clone().add(0, 2, 0), 30, 1.2, 2.0, 1.2, 0.05);
                            for (LivingEntity e : nearbyTargets(p, st, 4.5)) {
                                damageTarget(p, e, areaDmg * m);
                                e.addPotionEffect(new PotionEffect(PotionEffectType.LEVITATION, 20, 0));
                            }
                        }, 14L);
                    }
                    case 5 -> {
                        Location zone = p.getLocation().clone();
                        zone.getWorld().playSound(zone, Sound.BLOCK_BEACON_DEACTIVATE, 1f, 0.8f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.LUNAR, System.currentTimeMillis() + ultMs));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.SPEED, (int) (ultMs / 50), 1));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (ultMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(zone.getWorld())) {
                                    cancel();
                                    return;
                                }
                                spawnRing(zone, radius + 1, 36, Particle.DUST, dust);
                                for (LivingEntity e : nearbyTargets(p, zone, radius + 1)) {
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.DARKNESS, 40, 0));
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.WEAKNESS, 40, 0));
                                    damageTarget(p, e, 2.0);
                                }
                                ticks += 20;
                            }
                        }.runTaskTimer(this, 0L, 20L);
                    }
                }
            }
            case STORM -> {
                double m = hasUlt(p.getUniqueId(), GemType.STORM) ? 1.3 : 1.0;
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_PHANTOM_FLAP, 1f, 1.1f);
                        launchProj(p, Particle.ELECTRIC_SPARK, dust, 1.4, range, 1.3, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.CLOUD, loc, 12, 0.4, 0.4, 0.4, 0.05);
                            if (t != null) {
                                damageTarget(p, t, projDmg * m);
                                t.setVelocity(loc.getDirection().setY(0.3).normalize().multiply(0.9));
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_LIGHTNING_BOLT_THUNDER, 0.4f, 1.6f);
                        safeDash(p, 1.35, 10, l -> l.getWorld().spawnParticle(Particle.CLOUD, l, 8, 0.3, 0.3, 0.3, 0.02),
                            (l, hits) -> hits.forEach(e -> {
                                damageTarget(p, e, 2.5 * m);
                                e.setVelocity(safeDirBetween(l, e.getLocation()).multiply(0.8).setY(0.25));
                            }));
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_BEACON_AMBIENT, 1f, 1.3f);
                        spawnRing(p.getLocation(), 1.4, 20, Particle.ELECTRIC_SPARK, dust);
                        shields.put(p.getUniqueId(), new ShieldState(0.30, 0.45, 0, false, false, true, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        Vector dir = safeHorizDir(p);
                        Location pos = p.getLocation().clone().add(dir.clone().multiply(2));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (stdMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(pos.getWorld())) {
                                    cancel();
                                    return;
                                }
                                pos.add(dir.clone().multiply(0.3));
                                spawnRing(pos.clone().add(0, 1.5, 0), 3.8, 24, Particle.CLOUD, dust);
                                pos.getWorld().spawnParticle(Particle.ELECTRIC_SPARK, pos.clone().add(0, 1.5, 0), 12, 1.5, 0.8, 1.5, 0.05);
                                for (LivingEntity e : nearbyTargets(p, pos, 4.2)) {
                                    damageTarget(p, e, 2.2 * m);
                                    e.setVelocity(e.getVelocity().add(safeDirBetween(e.getLocation(), pos).multiply(0.4)));
                                }
                                ticks += 15;
                            }
                        }.runTaskTimer(this, 0L, 15L);
                    }
                    case 5 -> {
                        Location eye = p.getLocation().clone();
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.STORM, System.currentTimeMillis() + ultMs));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (ultMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(eye.getWorld())) {
                                    cancel();
                                    return;
                                }
                                spawnRing(eye, radius + 2, 42, Particle.ELECTRIC_SPARK, dust);
                                for (LivingEntity e : nearbyTargets(p, eye, radius + 2)) damageTarget(p, e, 2.5 * m);
                                ticks += 20;
                            }
                        }.runTaskTimer(this, 0L, 20L);
                    }
                }
            }
            case CRYSTAL -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_AMETHYST_BLOCK_BREAK, 1f, 1.5f);
                        launchProj(p, Particle.DUST, dust, 1.55, range, 1.1, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.CRIT, loc, 14, 0.25, 0.25, 0.25, 0.1);
                            if (t != null) damageTarget(p, t, projDmg * 1.1);
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_AMETHYST_CLUSTER_STEP, 1f, 1.4f);
                        safeDash(p, 1.2, 10, l -> l.getWorld().spawnParticle(Particle.DUST, l, 10, 0.25, 0.3, 0.25, 0, dust),
                            (l, hits) -> hits.forEach(e -> damageTarget(p, e, 3.0)));
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_AMETHYST_BLOCK_PLACE, 1f, 1.2f);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.ABSORPTION, (int) (stdMs / 50), 1));
                        shields.put(p.getUniqueId(), new ShieldState(0.40, 0.40, 0, false, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        Location c = targetPoint(p, 10.0);
                        spawnRing(c, 4.5, 24, Particle.DUST, dust);
                        Bukkit.getScheduler().runTaskLater(this, () -> {
                            if (!p.isOnline() || p.isDead() || !p.getWorld().equals(c.getWorld())) return;
                            c.getWorld().playSound(c, Sound.BLOCK_GLASS_BREAK, 1.2f, 0.7f);
                            c.getWorld().spawnParticle(Particle.EXPLOSION, c, 2, 0.5, 0.5, 0.5, 0);
                            for (LivingEntity e : nearbyTargets(p, c, 5.0)) damageTarget(p, e, areaDmg * 1.15);
                        }, 12L);
                    }
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_AMETHYST_BLOCK_CHIME, 1f, 0.8f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.CRYSTAL, System.currentTimeMillis() + ultMs));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.RESISTANCE, (int) (ultMs / 50), 0));
                        buildTempFortress(p.getLocation(), Material.AMETHYST_BLOCK, ultMs / 50);
                    }
                }
            }
            case VENOM -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_SPIDER_AMBIENT, 1f, 1.4f);
                        launchProj(p, Particle.DUST, dust, 1.3, range, 1.1, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.ITEM_SLIME, loc, 14, 0.3, 0.3, 0.3, 0.05);
                            if (t != null) {
                                damageTarget(p, t, projDmg * 0.8);
                                t.addPotionEffect(new PotionEffect(PotionEffectType.POISON, 80, 1));
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_SLIME_BLOCK_STEP, 1f, 1.2f);
                        safeDash(p, 1.25, 10, l -> {
                            l.getWorld().spawnParticle(Particle.DUST, l, 10, 0.3, 0.1, 0.3, 0, dust);
                            for (LivingEntity e : nearbyTargets(p, l, 2.0)) e.addPotionEffect(new PotionEffect(PotionEffectType.POISON, 60, 0));
                        }, null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_WITCH_DRINK, 1f, 1.2f);
                        p.removePotionEffect(PotionEffectType.POISON);
                        p.removePotionEffect(PotionEffectType.WITHER);
                        p.removePotionEffect(PotionEffectType.SLOWNESS);
                        p.removePotionEffect(PotionEffectType.WEAKNESS);
                        p.removePotionEffect(PotionEffectType.BLINDNESS);
                        shields.put(p.getUniqueId(), new ShieldState(0.25, 0.25, 0, false, false, false, false, true, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        Location cloud = p.getLocation().clone();
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (stdMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(cloud.getWorld())) {
                                    cancel();
                                    return;
                                }
                                cloud.getWorld().spawnParticle(Particle.DUST, cloud.clone().add(0, 1, 0), 30, radius * 0.5, 0.8, radius * 0.5, 0, dust);
                                for (LivingEntity e : nearbyTargets(p, cloud, radius)) {
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.POISON, 45, 0));
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.WEAKNESS, 45, 0));
                                }
                                ticks += 20;
                            }
                        }.runTaskTimer(this, 0L, 20L);
                    }
                    case 5 -> {
                        Location dom = p.getLocation().clone();
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.VENOM, System.currentTimeMillis() + ultMs));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (ultMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(dom.getWorld())) {
                                    cancel();
                                    return;
                                }
                                spawnRing(dom, radius + 2, 40, Particle.DUST, dust);
                                for (LivingEntity e : nearbyTargets(p, dom, radius + 2)) {
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.POISON, 50, 1));
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.WITHER, 40, 0));
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 40, 0));
                                }
                                ticks += 20;
                            }
                        }.runTaskTimer(this, 0L, 20L);
                    }
                }
            }
            case SPIRIT -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.PARTICLE_SOUL_ESCAPE, 1f, 1.3f);
                        launchProj(p, Particle.SOUL_FIRE_FLAME, dust, 1.25, range, 1.2, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.SOUL, loc, 14, 0.3, 0.3, 0.3, 0.05);
                            if (t != null) {
                                damageTarget(p, t, projDmg * 0.9);
                                healEntity(p, 2.0);
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_VEX_AMBIENT, 1f, 1.5f);
                        Location d = safeTeleport(p, 9.0);
                        p.teleport(d);
                        p.setFallDistance(0f);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.SPEED, 40, 0));
                        d.getWorld().spawnParticle(Particle.SOUL, d.clone().add(0, 1, 0), 18, 0.4, 0.5, 0.4, 0.03);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_SOUL_SAND_PLACE, 1f, 1.4f);
                        spawnRing(p.getLocation(), 1.3, 20, Particle.SOUL_FIRE_FLAME, dust);
                        shields.put(p.getUniqueId(), new ShieldState(0.30, 0.30, 0, false, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_WARDEN_SONIC_BOOM, 0.5f, 1.6f);
                        spawnRing(p.getLocation(), radius, 36, Particle.SOUL_FIRE_FLAME, dust);
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), radius)) {
                            damageTarget(p, e, areaDmg * 0.9);
                            e.addPotionEffect(new PotionEffect(PotionEffectType.GLOWING, 80, 0));
                        }
                    }
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_ALLAY_DEATH, 0.8f, 1.2f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.SPIRIT, System.currentTimeMillis() + ultMs));
                        int ticks = (int) (ultMs / 50);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.SPEED, ticks, 1));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.JUMP_BOOST, ticks, 1));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.RESISTANCE, ticks, 1));
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), 16.0)) e.addPotionEffect(new PotionEffect(PotionEffectType.GLOWING, ticks, 0));
                    }
                }
            }
            case METAL -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_ANVIL_LAND, 0.6f, 1.8f);
                        launchProj(p, Particle.CRIT, dust, 1.6, range, 1.1, (loc, t) -> {
                            if (t != null) damageTarget(p, t, projDmg * 1.15);
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_IRON_GOLEM_STEP, 1f, 1.1f);
                        safeDash(p, 1.15, 10, l -> l.getWorld().spawnParticle(Particle.CRIT, l, 8, 0.2, 0.3, 0.2, 0.05),
                            (l, hits) -> hits.forEach(e -> {
                                damageTarget(p, e, 4.0);
                                e.setVelocity(p.getLocation().getDirection().normalize().multiply(1.1).setY(0.3));
                            }));
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.ITEM_ARMOR_EQUIP_IRON, 1f, 0.8f);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.RESISTANCE, (int) (stdMs / 50), 1));
                        shields.put(p.getUniqueId(), new ShieldState(0.45, 0.45, 0, false, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> new BukkitRunnable() {
                        int wave = 0;
                        @Override public void run() {
                            if (wave >= 5 || !p.isOnline() || p.isDead()) { cancel(); return; }
                            p.playSound(p.getLocation(), Sound.ENTITY_ARROW_SHOOT, 0.8f, 1.6f);
                            Vector dir = p.getEyeLocation().getDirection().normalize().add(
                                new Vector((Math.random() - 0.5) * 0.15, (Math.random() - 0.5) * 0.1, (Math.random() - 0.5) * 0.15));
                            launchProj(p, p.getEyeLocation(), dir, Particle.CRIT, dust, 1.6, 18.0, 1.1, (loc, t) -> {
                                if (t != null) damageTarget(p, t, areaDmg * 0.38);
                            });
                            wave++;
                        }
                    }.runTaskTimer(this, 0L, 6L);
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_ANVIL_USE, 1f, 0.7f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.METAL, System.currentTimeMillis() + ultMs));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.RESISTANCE, (int) (ultMs / 50), 1));
                        buildTempFortress(p.getLocation(), Material.IRON_BLOCK, ultMs / 50);
                    }
                }
            }
            case ECHO -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_SCULK_SENSOR_CLICKING, 1f, 1.4f);
                        Location eye = p.getEyeLocation();
                        Vector step = eye.getDirection().normalize().multiply(0.8);
                        Set<UUID> hit = new HashSet<>();
                        for (int i = 1; i <= 12; i++) {
                            Location pt = eye.clone().add(step.clone().multiply(i));
                            pt.getWorld().spawnParticle(Particle.SONIC_BOOM, pt, 1, 0, 0, 0, 0);
                            for (LivingEntity e : nearbyTargets(p, pt, 1.6)) {
                                if (hit.add(e.getUniqueId())) {
                                    damageTarget(p, e, projDmg * 0.9);
                                    e.setVelocity(step.clone().normalize().multiply(0.7).setY(0.2));
                                }
                            }
                        }
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_WARDEN_STEP, 1f, 1.5f);
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), 3.5)) {
                            e.setVelocity(safeDirBetween(p.getLocation(), e.getLocation()).multiply(0.9).setY(0.3));
                        }
                        safeDash(p, 1.4, 8, l -> l.getWorld().spawnParticle(Particle.SONIC_BOOM, l, 1, 0, 0, 0, 0), null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_SCULK_SHRIEKER_SHRIEK, 0.5f, 1.5f);
                        shields.put(p.getUniqueId(), new ShieldState(0.30, 0.35, 0, false, true, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_WARDEN_SONIC_BOOM, 1f, 1.0f);
                        Location eye = p.getEyeLocation();
                        Vector dir = eye.getDirection().normalize();
                        for (int i = 1; i <= 16; i++) {
                            Location pt = eye.clone().add(dir.clone().multiply(i * 0.9));
                            pt.getWorld().spawnParticle(Particle.SONIC_BOOM, pt, 1, 0, 0, 0, 0);
                            for (LivingEntity e : nearbyTargets(p, pt, 2.0)) {
                                damageTarget(p, e, areaDmg * 1.15);
                                e.setVelocity(dir.clone().multiply(1.3).setY(0.4));
                                e.addPotionEffect(new PotionEffect(PotionEffectType.DARKNESS, 40, 0));
                            }
                        }
                    }
                    case 5 -> {
                        Location zone = p.getLocation().clone();
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.ECHO, System.currentTimeMillis() + ultMs));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (ultMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(zone.getWorld())) {
                                    cancel();
                                    return;
                                }
                                spawnRing(zone, radius + 1.5, 32, Particle.SONIC_BOOM, dust);
                                for (LivingEntity e : nearbyTargets(p, zone, radius + 1.5)) {
                                    damageTarget(p, e, 2.5);
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.MINING_FATIGUE, 40, 1));
                                    e.addPotionEffect(new PotionEffect(PotionEffectType.GLOWING, 40, 0));
                                }
                                ticks += 30;
                            }
                        }.runTaskTimer(this, 0L, 30L);
                    }
                }
            }
            case AQUA -> {
                boolean wet = p.isInWater() || p.getWorld().hasStorm();
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_PUFFER_FISH_BLOW_UP, 1f, 1.3f);
                        launchProj(p, Particle.BUBBLE_POP, dust, 1.2, range, 1.2, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.BUBBLE_POP, loc, 18, 0.4, 0.4, 0.4, 0.1);
                            if (t != null) {
                                damageTarget(p, t, projDmg * (wet ? 1.15 : 0.9));
                                t.setVelocity(loc.getDirection().normalize().multiply(0.7).setY(0.45));
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_DOLPHIN_SWIM, 1f, 1.3f);
                        shields.put(p.getUniqueId(), new ShieldState(0.20, 0.20, 0, false, false, false, false, false, false, System.currentTimeMillis() + 1500L));
                        safeDash(p, wet ? 1.55 : 1.2, 10, l -> l.getWorld().spawnParticle(Particle.BUBBLE_POP, l, 10, 0.3, 0.3, 0.3, 0.05), null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_BUBBLE_COLUMN_UPWARDS_AMBIENT, 1f, 1.2f);
                        p.setRemainingAir(p.getMaximumAir());
                        shields.put(p.getUniqueId(), new ShieldState(0.35, 0.35, 0, false, false, false, false, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_PLAYER_SPLASH_HIGH_SPEED, 1f, 1.0f);
                        double r = wet ? radius + 2.0 : radius;
                        spawnRing(p.getLocation(), r, 36, Particle.SPLASH, dust);
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), r)) damageTarget(p, e, areaDmg * (wet ? 1.2 : 0.85));
                    }
                    case 5 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_CONDUIT_ACTIVATE, 1f, 1.3f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.AQUA, System.currentTimeMillis() + ultMs));
                        int ticks = (int) (ultMs / 50);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.WATER_BREATHING, ticks, 0));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.DOLPHINS_GRACE, ticks, 1));
                        p.addPotionEffect(new PotionEffect(PotionEffectType.RESISTANCE, ticks, wet ? 1 : 0));
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), radius)) damageTarget(p, e, ultDmg * 0.7);
                    }
                }
            }
            case NATURE -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_SNOWBALL_THROW, 1f, 1.4f);
                        launchProj(p, Particle.COMPOSTER, dust, 1.45, range, 1.1, (loc, t) -> {
                            if (t != null) damageTarget(p, t, projDmg);
                        });
                    }
                    case 2 -> {
                        String g = p.getLocation().clone().add(0, -1, 0).getBlock().getType().name();
                        boolean nat = g.contains("GRASS") || g.contains("DIRT") || g.contains("LEAVES") || g.contains("LOG");
                        p.playSound(p.getLocation(), Sound.BLOCK_VINE_STEP, 1f, 1.2f);
                        safeDash(p, nat ? 1.5 : 1.2, 10, l -> l.getWorld().spawnParticle(Particle.COMPOSTER, l, 8, 0.3, 0.2, 0.3, 0.02), null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_WOOD_PLACE, 1f, 1.1f);
                        spawnRing(p.getLocation(), 1.3, 20, Particle.COMPOSTER, dust);
                        shields.put(p.getUniqueId(), new ShieldState(0.30, 0.30, 0, false, false, false, true, false, false, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_ROOTED_DIRT_BREAK, 1f, 0.8f);
                        spawnRing(p.getLocation(), radius, 32, Particle.DUST, dust);
                        for (LivingEntity e : nearbyTargets(p, p.getLocation(), radius)) {
                            damageTarget(p, e, areaDmg * 0.7);
                            e.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 50, 5));
                            e.setVelocity(new Vector(0, -0.2, 0));
                        }
                    }
                    case 5 -> {
                        Location sanct = p.getLocation().clone();
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.NATURE, System.currentTimeMillis() + ultMs));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (ultMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(sanct.getWorld())) {
                                    cancel();
                                    return;
                                }
                                spawnRing(sanct, radius + 1, 36, Particle.COMPOSTER, dust);
                                for (Player ally : sanct.getWorld().getPlayers()) {
                                    if (!ally.isDead() && ally.getLocation().distance(sanct) <= radius + 1 && isAlly(p, ally)) {
                                        ally.addPotionEffect(new PotionEffect(PotionEffectType.RESISTANCE, 35, 0, true, false));
                                        ally.addPotionEffect(new PotionEffect(PotionEffectType.REGENERATION, 35, 0, true, false));
                                    }
                                }
                                for (LivingEntity e : nearbyTargets(p, sanct, radius + 1)) e.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 30, 2));
                                ticks += 20;
                            }
                        }.runTaskTimer(this, 0L, 20L);
                    }
                }
            }
            case COSMIC -> {
                switch (slot) {
                    case 1 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_FIREWORK_ROCKET_LAUNCH, 1f, 1.6f);
                        launchProj(p, Particle.WITCH, dust, 1.4, range, 1.2, (loc, t) -> {
                            loc.getWorld().spawnParticle(Particle.PORTAL, loc, 20, 0.4, 0.4, 0.4, 0.1);
                            for (LivingEntity e : nearbyTargets(p, loc, 3.0)) {
                                e.setVelocity(e.getVelocity().add(safeDirBetween(e.getLocation(), loc).multiply(0.5)));
                                if (t != null && e.getUniqueId().equals(t.getUniqueId())) damageTarget(p, e, projDmg);
                            }
                        });
                    }
                    case 2 -> {
                        p.playSound(p.getLocation(), Sound.ENTITY_ENDERMAN_TELEPORT, 0.7f, 1.6f);
                        p.addPotionEffect(new PotionEffect(PotionEffectType.SLOW_FALLING, 60, 0));
                        safeDash(p, 1.35, 10, l -> l.getWorld().spawnParticle(Particle.PORTAL, l, 10, 0.3, 0.3, 0.3, 0.05), null);
                    }
                    case 3 -> {
                        p.playSound(p.getLocation(), Sound.BLOCK_BEACON_ACTIVATE, 0.8f, 1.6f);
                        spawnRing(p.getLocation(), 1.4, 24, Particle.PORTAL, dust);
                        shields.put(p.getUniqueId(), new ShieldState(0.35, 0.35, 0, false, false, false, false, false, true, System.currentTimeMillis() + stdMs));
                    }
                    case 4 -> {
                        Location target = targetPoint(p, 16.0);
                        spawnRing(target, 4.5, 24, Particle.DUST, dust);
                        new BukkitRunnable() {
                            int y = 10;
                            @Override public void run() {
                                if (!p.isOnline() || p.isDead() || !p.getWorld().equals(target.getWorld())) {
                                    cancel();
                                    return;
                                }
                                if (y > 0) {
                                    Location m = target.clone().add(0, y, 0);
                                    m.getWorld().spawnParticle(Particle.FLAME, m, 14, 0.3, 0.3, 0.3, 0.02);
                                    m.getWorld().spawnParticle(Particle.PORTAL, m, 10, 0.3, 0.3, 0.3, 0.05);
                                    y -= 2;
                                    return;
                                }
                                target.getWorld().playSound(target, Sound.ENTITY_GENERIC_EXPLODE, 1f, 0.8f);
                                target.getWorld().spawnParticle(Particle.EXPLOSION, target, 3, 0.8, 0.5, 0.8, 0);
                                for (LivingEntity e : nearbyTargets(p, target, 5.0)) {
                                    damageTarget(p, e, areaDmg * 1.15);
                                    e.setVelocity(e.getVelocity().setY(0.5));
                                }
                                cancel();
                            }
                        }.runTaskTimer(this, 0L, 2L);
                    }
                    case 5 -> {
                        Location bh = targetPoint(p, 12.0).add(0, 1.2, 0);
                        bh.getWorld().playSound(bh, Sound.BLOCK_PORTAL_TRIGGER, 0.8f, 0.6f);
                        ultimates.put(p.getUniqueId(), new UltimateState(GemType.COSMIC, System.currentTimeMillis() + ultMs));
                        new BukkitRunnable() {
                            int ticks = 0;
                            @Override public void run() {
                                if (ticks >= (ultMs / 50) || !p.isOnline() || p.isDead() || !p.getWorld().equals(bh.getWorld())) {
                                    cancel();
                                    return;
                                }
                                bh.getWorld().spawnParticle(Particle.PORTAL, bh, 45, 0.8, 0.8, 0.8, 0.4);
                                spawnRing(bh, 8.5, 36, Particle.DUST, dust);
                                for (LivingEntity e : nearbyTargets(p, bh, 8.5)) {
                                    e.setVelocity(safeDirBetween(e.getLocation(), bh).multiply(0.45));
                                    if (ticks % 20 == 0) damageTarget(p, e, 2.5);
                                }
                                ticks += 5;
                            }
                        }.runTaskTimer(this, 0L, 5L);
                    }
                }
            }
        }
        return true;
    }

    // ==================== ABILITY HELPERS ====================

    private boolean hasUlt(UUID uuid, GemType gem) {
        UltimateState s = ultimates.get(uuid);
        if (s == null) return false;
        if (System.currentTimeMillis() > s.expiresAt) { ultimates.remove(uuid); return false; }
        return s.gem == gem;
    }

    private void buildTempFortress(Location center, Material mat, long ticks) {
        World world = center.getWorld();
        if (world == null) return;
        boolean respectSpawn = getConfig().getBoolean("pvp.respect-spawn-protection", true);
        for (int x = -3; x <= 3; x++) {
            for (int z = -3; z <= 3; z++) {
                double d = Math.hypot(x, z);
                if (d >= 2.4 && d <= 3.4) {
                    for (int y = 0; y <= 2; y++) {
                        Block b = center.clone().add(x, y, z).getBlock();
                        if (respectSpawn && isInsideSpawnProtection(b.getLocation())) continue;
                        if (b.getType() == Material.AIR || b.getType() == Material.CAVE_AIR) {
                            BlockKey key = BlockKey.of(b);
                            b.setType(mat, false);
                            temporaryBlocks.put(key, mat);
                            Bukkit.getScheduler().runTaskLater(this, () -> {
                                Material expected = temporaryBlocks.remove(key);
                                if (expected != null) {
                                    Block target = world.getBlockAt(key.x(), key.y(), key.z());
                                    if (target.getType() == expected) {
                                        target.setType(Material.AIR, false);
                                    }
                                }
                            }, ticks);
                        }
                    }
                }
            }
        }
    }

    private void cleanupAllTempStates() {
        shields.clear();
        ultimates.clear();
        bloomHealExpiry.clear();
        for (var entry : new ArrayList<>(temporaryBlocks.entrySet())) {
            BlockKey key = entry.getKey();
            Material expected = entry.getValue();
            World w = Bukkit.getWorld(key.worldId());
            if (w != null) {
                Block b = w.getBlockAt(key.x(), key.y(), key.z());
                if (b.getType() == expected) {
                    b.setType(Material.AIR, false);
                }
            }
            temporaryBlocks.remove(key);
        }
    }

    private boolean isValidTarget(Player caster, Entity entity) {
        if (!(entity instanceof LivingEntity living) || entity.getUniqueId().equals(caster.getUniqueId()) || living.isDead()) return false;
        if (entity instanceof ArmorStand) return false;
        if (entity instanceof Player target) {
            if (target.getGameMode() == GameMode.CREATIVE || target.getGameMode() == GameMode.SPECTATOR) return false;
            if (!getConfig().getBoolean("pvp.enabled", true)) return false;
            if (getConfig().getBoolean("pvp.respect-world-pvp", true) && (!caster.getWorld().getPVP() || !target.getWorld().getPVP())) return false;
            if (getConfig().getBoolean("pvp.respect-spawn-protection", true) && isInsideSpawnProtection(target.getLocation())) return false;
            if (getConfig().getBoolean("pvp.ally-safe", true) && isAlly(caster, target)) return false;
            return true;
        }
        if (entity instanceof Animals || entity instanceof Villager || entity instanceof WaterMob || entity instanceof Ambient) {
            return getConfig().getBoolean("pvp.damage-passive-mobs", false);
        }
        return true;
    }

    private boolean isAlly(Player a, Player b) {
        if (a.getUniqueId().equals(b.getUniqueId())) return true;
        var sb = Bukkit.getScoreboardManager().getMainScoreboard();
        var tA = sb.getPlayerTeam(a);
        return tA != null && tA.equals(sb.getPlayerTeam(b)) && !tA.allowFriendlyFire();
    }

    @SuppressWarnings("deprecation")
    private boolean isInsideSpawnProtection(Location loc) {
        int r = Bukkit.getSpawnRadius();
        if (r <= 0 || loc.getWorld() == null) return false;
        Location sp = loc.getWorld().getSpawnLocation();
        return Math.abs(loc.getBlockX() - sp.getBlockX()) <= r && Math.abs(loc.getBlockZ() - sp.getBlockZ()) <= r;
    }

    private void damageTarget(Player caster, LivingEntity target, double amount) {
        if (!isValidTarget(caster, target)) return;
        double dmg = target instanceof Boss ? amount * getConfig().getDouble("pvp.boss-damage-multiplier", 1.0) : amount;
        DamageSource src = DamageSource.builder(DamageType.MAGIC).withCausingEntity(caster).withDirectEntity(caster).build();
        target.damage(dmg, src);
    }

    private void healEntity(LivingEntity ent, double amount) {
        if (ent == null || ent.isDead() || ent.getHealth() <= 0.0) return;
        var maxA = ent.getAttribute(Attribute.MAX_HEALTH);
        double maxHp = maxA != null ? maxA.getValue() : 20.0;
        ent.setHealth(Math.min(maxHp, ent.getHealth() + amount));
    }

    private List<LivingEntity> nearbyTargets(Player caster, Location center, double radius) {
        int cap = getConfig().getInt("abilities.max-entities-per-area", 24);
        List<LivingEntity> list = new ArrayList<>();
        World w = center.getWorld();
        if (w == null) return list;
        for (Entity e : w.getNearbyEntities(center, radius, radius, radius)) {
            if (isValidTarget(caster, e)) {
                list.add((LivingEntity) e);
                if (list.size() >= cap) break;
            }
        }
        return list;
    }

    private Location safeTeleport(Player p, double maxDist) {
        Location eye = p.getEyeLocation();
        Vector dir = eye.getDirection().normalize();
        RayTraceResult hit = p.getWorld().rayTraceBlocks(eye, dir, maxDist, FluidCollisionMode.NEVER, true);
        double dist = hit != null
            ? Math.max(0.0, hit.getHitPosition().distance(eye.toVector()) - 0.7)
            : maxDist;
        if (dist <= 0.05) return p.getLocation();

        Location candidate = eye.clone().add(dir.clone().multiply(dist));
        if (dir.getY() < 0.35) {
            candidate.add(0, -1.0, 0);
        }
        candidate.setYaw(p.getLocation().getYaw());
        candidate.setPitch(p.getLocation().getPitch());

        if (isSafeStandLocation(candidate)) return candidate;
        Location up = candidate.clone().add(0, 1.0, 0);
        if (isSafeStandLocation(up)) return up;
        Location down = candidate.clone().add(0, -1.0, 0);
        if (isSafeStandLocation(down)) return down;
        return p.getLocation();
    }

    private boolean isSafeStandLocation(Location loc) {
        Block feet = loc.getBlock();
        Block head = loc.clone().add(0, 1, 0).getBlock();
        return !feet.getType().isSolid() && !head.getType().isSolid();
    }

    private Location targetPoint(Player p, double maxDist) {
        Location eye = p.getEyeLocation();
        Vector dir = eye.getDirection().normalize();
        RayTraceResult hit = p.getWorld().rayTraceBlocks(eye, dir, maxDist, FluidCollisionMode.NEVER, true);
        if (hit != null) {
            return hit.getHitPosition().toLocation(p.getWorld());
        }
        Location end = eye.clone().add(dir.multiply(maxDist));
        RayTraceResult down = p.getWorld().rayTraceBlocks(end, new Vector(0, -1, 0), 12.0, FluidCollisionMode.NEVER, true);
        return down != null ? down.getHitPosition().toLocation(p.getWorld()) : end;
    }

    private Vector safeHorizDir(Player p) {
        Vector d = p.getLocation().getDirection().setY(0);
        if (d.lengthSquared() < 1e-6) {
            double yaw = Math.toRadians(p.getLocation().getYaw());
            return new Vector(-Math.sin(yaw), 0, Math.cos(yaw)).normalize();
        }
        return d.normalize();
    }

    private Vector safeDirBetween(Location from, Location to) {
        Vector v = to.toVector().subtract(from.toVector());
        if (v.lengthSquared() < 1e-6) {
            return new Vector(0, 0, 1);
        }
        return v.normalize();
    }

    private void safeDash(Player p, double speed, int durationTicks, Consumer<Location> trail, BiConsumer<Location, List<LivingEntity>> onHit) {
        p.setVelocity(p.getLocation().getDirection().normalize().multiply(speed));
        p.setFallDistance(0f);
        new BukkitRunnable() {
            int ticks = 0;
            @Override public void run() {
                if (!p.isOnline() || p.isDead() || ticks >= durationTicks) { cancel(); return; }
                Location loc = p.getLocation();
                if (trail != null) trail.accept(loc);
                if (onHit != null) {
                    List<LivingEntity> hits = nearbyTargets(p, loc, 1.8);
                    if (!hits.isEmpty()) onHit.accept(loc, hits);
                }
                ticks += 2;
            }
        }.runTaskTimer(this, 0L, 2L);
    }

    private void launchProj(Player caster, Particle part, Particle.DustOptions dust, double speed, double maxRange, double hitRadius, BiConsumer<Location, LivingEntity> onHit) {
        launchProj(caster, caster.getEyeLocation(), caster.getEyeLocation().getDirection().normalize(), part, dust, speed, maxRange, hitRadius, onHit);
    }

    private void launchProj(Player caster, Location start, Vector dir, Particle part, Particle.DustOptions dust, double speed, double maxRange, double hitRadius, BiConsumer<Location, LivingEntity> onHit) {
        if (dir.lengthSquared() < 1e-6) return;
        World world = start.getWorld();
        if (world == null) return;
        Vector norm = dir.clone().normalize();
        Location cur = start.clone();
        cur.setDirection(norm);
        double stepSize = 0.5;

        new BukkitRunnable() {
            double traveled = 0;
            @Override public void run() {
                if (!caster.isOnline() || caster.isDead() || !caster.getWorld().equals(world) || traveled >= maxRange) {
                    cancel();
                    return;
                }
                double rem = Math.min(speed, maxRange - traveled);
                while (rem > 1e-6) {
                    double inc = Math.min(stepSize, rem);
                    cur.add(norm.clone().multiply(inc));
                    traveled += inc;
                    rem -= inc;

                    if (cur.getBlock().getType().isSolid()) {
                        onHit.accept(cur, null);
                        cancel();
                        return;
                    }
                    if (part == Particle.DUST && dust != null) {
                        world.spawnParticle(Particle.DUST, cur, 2, 0.06, 0.06, 0.06, 0, dust);
                    } else {
                        world.spawnParticle(part, cur, 2, 0.06, 0.06, 0.06, 0.01);
                    }
                    for (Entity e : world.getNearbyEntities(cur, hitRadius, hitRadius, hitRadius)) {
                        if (isValidTarget(caster, e)) {
                            onHit.accept(cur, (LivingEntity) e);
                            cancel();
                            return;
                        }
                    }
                }
            }
        }.runTaskTimer(this, 0L, 1L);
    }

    private void spawnRing(Location c, double r, int pts, Particle p, Particle.DustOptions dust) {
        World w = c.getWorld();
        if (w == null) return;
        for (int i = 0; i < pts; i++) {
            double a = (2 * Math.PI * i) / pts;
            Location pt = c.clone().add(Math.cos(a) * r, 0.2, Math.sin(a) * r);
            if (p == Particle.DUST && dust != null) w.spawnParticle(Particle.DUST, pt, 1, 0, 0, 0, 0, dust);
            else w.spawnParticle(p, pt, 1, 0, 0, 0, 0);
        }
                                    }
// ==================== BUKKIT EVENT LISTENERS ====================

    private static final Set<String> BAD_POTION_KEYS = Set.of(
        "poison", "wither", "slowness", "mining_fatigue", "nausea",
        "blindness", "hunger", "weakness", "levitation", "unluck",
        "darkness", "bad_omen", "infested", "oozing", "weaving",
        "wind_charged", "trial_omen", "raid_omen"
    );

    private boolean isBadPotion(PotionEffectType type) {
        return type != null && BAD_POTION_KEYS.contains(type.getKey().getKey());
    }

    @EventHandler
    public void onJoin(PlayerJoinEvent event) {
        Player p = event.getPlayer();
        PlayerGemData data = loadOrCreatePlayer(p.getUniqueId(), p.getName());
        if (data == null) return;
        playerCache.put(p.getUniqueId(), data);
        reapplyPassives(p, data);

        if (!data.firstJoinComplete) {
            data.firstJoinComplete = true;
            data.markDirty();
            if (data.gem != null) {
                p.sendMessage(MINI.deserialize("<gold>[GemSMP]</gold> <green>You have been blessed with the " + gemTag(data.gem) + " <green>Gem!</green>"));
                if (getConfig().getBoolean("guidebook.give-on-first-join", true)) {
                    giveGuidebook(p, data);
                }
            }
            saveAsync(data);
        }
        Bukkit.getScheduler().runTaskLater(this, () -> {
            if (p.isOnline()) renderHud(p, data);
        }, 10L);
    }

    @EventHandler
    public void onQuit(PlayerQuitEvent event) {
        Player p = event.getPlayer();
        UUID id = p.getUniqueId();
        clearAttributeModifiers(p);
        shields.remove(id);
        ultimates.remove(id);
        bloomHealExpiry.remove(id);
        hudDirty.remove(id);
        lastHud.remove(id);
        lastCombatAt.remove(id);
        voltProcCooldown.remove(id);
        netRateLimit.remove(id);
        venomApplying.remove(id);
        reflectGuard.remove(id);
        PlayerGemData data = playerCache.remove(id);
        if (data != null) saveAsync(data);
    }

    @EventHandler
    public void onDeath(PlayerDeathEvent event) {
        UUID id = event.getEntity().getUniqueId();
        shields.remove(id);
        ultimates.remove(id);
        bloomHealExpiry.remove(id);
    }

    @EventHandler
    public void onRespawn(PlayerRespawnEvent event) {
        Player p = event.getPlayer();
        PlayerGemData data = playerCache.get(p.getUniqueId());
        if (data == null) return;
        Bukkit.getScheduler().runTaskLater(this, () -> {
            if (p.isOnline()) {
                reapplyPassives(p, data);
                renderHud(p, data);
            }
        }, 5L);
    }

    @EventHandler(priority = EventPriority.HIGH, ignoreCancelled = true)
    public void onTempBlockBreak(BlockBreakEvent e) {
        if (temporaryBlocks.containsKey(BlockKey.of(e.getBlock()))) {
            e.setCancelled(true);
        }
    }

    @EventHandler(priority = EventPriority.HIGH, ignoreCancelled = true)
    public void onEntityExplode(EntityExplodeEvent e) {
        e.blockList().removeIf(b -> temporaryBlocks.containsKey(BlockKey.of(b)));
    }

    @EventHandler(priority = EventPriority.HIGH, ignoreCancelled = true)
    public void onBlockExplode(BlockExplodeEvent e) {
        e.blockList().removeIf(b -> temporaryBlocks.containsKey(BlockKey.of(b)));
    }

    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onBlockPlace(BlockPlaceEvent e) {
        if (placedBlockCoords.size() >= 10000) {
            synchronized (placedBlockCoords) {
                var it = placedBlockCoords.iterator();
                if (it.hasNext()) { it.next(); it.remove(); }
            }
        }
        placedBlockCoords.add(coordKey(e.getBlock()));
    }

    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onBlockBreak(BlockBreakEvent e) {
        if (placedBlockCoords.remove(coordKey(e.getBlock()))) return;
        Material mat = e.getBlock().getType();
        if (mat == Material.AIR || mat.getHardness() <= 0.05f) return;
        long xp = VALUABLE_ORES.contains(mat)
            ? getConfig().getLong("progression.rewards.valuable-ore", 12L)
            : getConfig().getLong("progression.rewards.ordinary-block", 3L);
        grantXp(e.getPlayer(), xp);
    }

    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onEntityDeath(EntityDeathEvent e) {
        LivingEntity ent = e.getEntity();
        Player killer = ent.getKiller();
        if (killer == null || !rewardedMobs.add(ent.getUniqueId())) return;
        if (rewardedMobs.size() > 5000) {
            synchronized (rewardedMobs) {
                var it = rewardedMobs.iterator();
                if (it.hasNext()) { it.next(); it.remove(); }
            }
        }
        if (ent instanceof Player || ent instanceof Animals || ent instanceof Villager || ent instanceof WaterMob || ent instanceof Ambient) return;

        long xp;
        if (ent instanceof Boss || ent instanceof Warden) xp = getConfig().getLong("progression.rewards.boss-mob", 20L);
        else if (ent instanceof Ravager || ent instanceof Evoker || ent instanceof ElderGuardian || ent instanceof PiglinBrute) xp = getConfig().getLong("progression.rewards.elite-mob", 20L);
        else if (ent instanceof Monster || ent instanceof Slime || ent instanceof Ghast || ent instanceof Phantom || ent instanceof Shulker) xp = getConfig().getLong("progression.rewards.hostile-mob", 8L);
        else return;

        grantXp(killer, xp);
    }

    @EventHandler(priority = EventPriority.MONITOR)
    public void onAdvancement(PlayerAdvancementDoneEvent e) {
        var d = e.getAdvancement().getDisplay();
        if (d != null && d.doesAnnounceToChat() && (d.frame() == AdvancementDisplay.Frame.CHALLENGE || d.frame() == AdvancementDisplay.Frame.GOAL)) {
            grantXp(e.getPlayer(), getConfig().getLong("progression.rewards.major-advancement", 50L));
        }
    }

    @EventHandler(priority = EventPriority.HIGH, ignoreCancelled = true)
    public void onDamage(EntityDamageEvent e) {
        if (!(e.getEntity() instanceof Player victim)) return;
        var cause = e.getCause();
        if (cause == EntityDamageEvent.DamageCause.VOID
            || cause == EntityDamageEvent.DamageCause.SUICIDE
            || cause == EntityDamageEvent.DamageCause.WORLD_BORDER
            || cause.name().equals("KILL")) {
            return;
        }

        lastCombatAt.put(victim.getUniqueId(), System.currentTimeMillis());
        PlayerGemData data = playerCache.get(victim.getUniqueId());
        double origDmg = e.getDamage();
        double dmg = origDmg;

        if (data != null && data.gem != null) {
            switch (data.gem) {
                case EMBER -> {
                    if (cause == EntityDamageEvent.DamageCause.FIRE || cause == EntityDamageEvent.DamageCause.FIRE_TICK
                        || cause == EntityDamageEvent.DamageCause.LAVA || cause == EntityDamageEvent.DamageCause.HOT_FLOOR) {
                        dmg *= 0.55;
                    }
                }
                case GALE, COSMIC -> { if (cause == EntityDamageEvent.DamageCause.FALL) dmg *= 0.55; }
                case TERRA, CRYSTAL -> dmg *= 0.92;
                case FROST -> { if (cause == EntityDamageEvent.DamageCause.FREEZE) { e.setCancelled(true); return; } }
                case VOLT -> {
                    long now = System.currentTimeMillis();
                    if (now - voltProcCooldown.getOrDefault(victim.getUniqueId(), 0L) >= 12000L) {
                        voltProcCooldown.put(victim.getUniqueId(), now);
                        victim.addPotionEffect(new PotionEffect(PotionEffectType.SPEED, 50, 0, true, false));
                    }
                }
                default -> {}
            }
        }

        ShieldState shield = shields.get(victim.getUniqueId());
        if (shield != null) {
            if (System.currentTimeMillis() > shield.expiresAt) {
                shields.remove(victim.getUniqueId());
            } else {
                if (cause == EntityDamageEvent.DamageCause.FALL && shield.absorbFall) {
                    e.setCancelled(true);
                    return;
                }
                double red = cause == EntityDamageEvent.DamageCause.PROJECTILE ? shield.projRed : shield.red;
                dmg *= Math.max(0.1, 1.0 - red);
            }
        }

        if (Math.abs(dmg - origDmg) > 1e-6) {
            e.setDamage(Math.max(0.0, dmg));
        }
    }

    @EventHandler(priority = EventPriority.HIGH, ignoreCancelled = true)
    public void onDamageByEntity(EntityDamageByEntityEvent e) {
        if (e.getDamager() instanceof Player attacker) {
            lastCombatAt.put(attacker.getUniqueId(), System.currentTimeMillis());
            if (hasUlt(attacker.getUniqueId(), GemType.SPIRIT) && e.getEntity() instanceof LivingEntity) {
                healEntity(attacker, 1.5);
            }
        }
        if (!(e.getEntity() instanceof Player victim)) return;
        if (e.getDamageSource().getDamageType() == DamageType.THORNS) return;

        ShieldState shield = shields.get(victim.getUniqueId());
        if (shield == null || System.currentTimeMillis() > shield.expiresAt) return;

        if (e.getDamager() instanceof LivingEntity att && !att.getUniqueId().equals(victim.getUniqueId())
            && isValidTarget(victim, att) && reflectGuard.add(victim.getUniqueId())) {
            try {
                if (shield.burn) att.setFireTicks(Math.max(att.getFireTicks(), 60));
                if (shield.chill) att.addPotionEffect(new PotionEffect(PotionEffectType.SLOWNESS, 50, 1));
                DamageSource thornsSrc = DamageSource.builder(DamageType.THORNS).withCausingEntity(victim).withDirectEntity(victim).build();
                if (!reflectGuard.contains(att.getUniqueId())) {
                    if (shield.shock) att.damage(1.5, thornsSrc);
                    if (shield.thorn) att.damage(2.0, thornsSrc);
                    if (shield.reflect > 0.0) att.damage(e.getDamage() * shield.reflect, thornsSrc);
                }
            } finally {
                reflectGuard.remove(victim.getUniqueId());
            }
        }
    }

    @EventHandler(priority = EventPriority.HIGH, ignoreCancelled = true)
    public void onPotionEffect(EntityPotionEffectEvent e) {
        if (!(e.getEntity() instanceof Player p)) return;
        if (e.getAction() != EntityPotionEffectEvent.Action.ADDED
            && e.getAction() != EntityPotionEffectEvent.Action.CHANGED) return;

        PotionEffect eff = e.getNewEffect();
        if (eff == null) return;
        PotionEffectType t = eff.getType();
        if (!isBadPotion(t)) return;

        ShieldState shield = shields.get(p.getUniqueId());
        if (shield != null && System.currentTimeMillis() <= shield.expiresAt && shield.statusImmune) {
            e.setCancelled(true);
            return;
        }

        PlayerGemData data = playerCache.get(p.getUniqueId());
        if (data != null && data.gem == GemType.VENOM && eff.getDuration() > 1 && venomApplying.add(p.getUniqueId())) {
            try {
                e.setCancelled(true);
                int reducedTicks = Math.max(1, (int) Math.round(eff.getDuration() * 0.70));
                p.addPotionEffect(new PotionEffect(t, reducedTicks, eff.getAmplifier(), eff.isAmbient(), eff.hasParticles(), eff.hasIcon()));
            } finally {
                venomApplying.remove(p.getUniqueId());
            }
        }
    }

    private String coordKey(Block b) {
        return b.getWorld().getUID() + ":" + b.getX() + ":" + b.getY() + ":" + b.getZ();
    }

    // ==================== COMMANDS ====================

    private final class GemCommands implements CommandExecutor, TabCompleter {

        @Override
        public boolean onCommand(@NotNull CommandSender sender, @NotNull Command cmd, @NotNull String label, @NotNull String[] args) {
            String name = cmd.getName().toLowerCase();
            if (name.equals("gemlist")) {
                sender.sendMessage(MINI.deserialize("<gold>=== All 20 Gem SMP Gems ===</gold>"));
                for (GemType g : GemType.values()) {
                    sender.sendMessage(MINI.deserialize(gemTag(g) + " <gray>- " + g.title + " (" + g.style + ")</gray>"));
                }
                return true;
            }

            if (name.equals("gemadmin")) {
                if (!sender.hasPermission("gemsmp.admin")) {
                    sender.sendMessage(MINI.deserialize("<red>You do not have permission.</red>"));
                    return true;
                }
                if (args.length == 0) {
                    sender.sendMessage(MINI.deserialize("<red>Usage: /gemadmin <set|xp|level|reset|cooldowns|reload|info></red>"));
                    return true;
                }
                switch (args[0].toLowerCase()) {
                    case "reload" -> {
                        reloadConfig();
                        for (Player p : Bukkit.getOnlinePlayers()) {
                            PlayerGemData data = playerCache.get(p.getUniqueId());
                            if (data != null) renderHud(p, data);
                        }
                        sender.sendMessage(MINI.deserialize("<green>GemSMP config reloaded.</green>"));
                    }
                    case "set" -> {
                        if (args.length < 3) {
                            sender.sendMessage(MINI.deserialize("<red>Usage: /gemadmin set <player> <gem></red>"));
                            return true;
                        }
                        GemType gem = GemType.fromInput(args[2]);
                        PlayerGemData data = resolveTarget(args[1]);
                        if (gem == null || data == null) {
                            sender.sendMessage(MINI.deserialize("<red>Invalid player or gem.</red>"));
                            return true;
                        }
                        data.gem = gem;
                        data.cooldowns.clear();
                        data.markDirty();
                        shields.remove(data.uuid);
                        ultimates.remove(data.uuid);
                        bloomHealExpiry.remove(data.uuid);
                        saveAsync(data);
                        Player on = Bukkit.getPlayer(data.uuid);
                        if (on != null) {
                            reapplyPassives(on, data);
                            renderHud(on, data);
                            on.sendMessage(MINI.deserialize("<gold>Your gem was set to " + gemTag(gem) + "<gold>!</gold>"));
                        }
                        sender.sendMessage(MINI.deserialize("<green>Set " + data.username + "'s gem to " + gem.displayName + ".</green>"));
                    }
                    case "xp" -> {
                        if (args.length < 3) {
                            sender.sendMessage(MINI.deserialize("<red>Usage: /gemadmin xp <player> <amount></red>"));
                            return true;
                        }
                        PlayerGemData data = resolveTarget(args[1]);
                        if (data == null) {
                            sender.sendMessage(MINI.deserialize("<red>Player not found.</red>"));
                            return true;
                        }
                        long amt;
                        try {
                            amt = Long.parseLong(args[2]);
                        } catch (NumberFormatException ex) {
                            sender.sendMessage(MINI.deserialize("<red>Invalid XP number.</red>"));
                            return true;
                        }
                        Player on = Bukkit.getPlayer(data.uuid);
                        if (on != null && amt > 0) {
                            grantXp(on, amt);
                        } else {
                            int oldLevel = data.level;
                            data.totalXp = Math.max(0L, data.totalXp + amt);
                            data.level = calculateLevel(data.totalXp);
                            data.markDirty();
                            saveAsync(data);
                            if (on != null) {
                                if (data.level > oldLevel) {
                                    for (int lvl = oldLevel + 1; lvl <= data.level; lvl++) announceLevelUp(on, data, lvl);
                                }
                                renderHud(on, data);
                            }
                        }
                        sender.sendMessage(MINI.deserialize("<green>Updated XP for " + data.username + " (" + data.totalXp + " XP, Lv." + data.level + ").</green>"));
                    }
                    case "level" -> {
                        if (args.length < 3) {
                            sender.sendMessage(MINI.deserialize("<red>Usage: /gemadmin level <player> <1-5></red>"));
                            return true;
                        }
                        PlayerGemData data = resolveTarget(args[1]);
                        if (data == null) {
                            sender.sendMessage(MINI.deserialize("<red>Player not found.</red>"));
                            return true;
                        }
                        int lvl;
                        try {
                            lvl = Math.clamp(Integer.parseInt(args[2]), 1, 5);
                        } catch (NumberFormatException ex) {
                            sender.sendMessage(MINI.deserialize("<red>Invalid level (1-5).</red>"));
                            return true;
                        }
                        int oldLevel = data.level;
                        data.level = lvl;
                        data.totalXp = getThreshold(lvl);
                        data.markDirty();
                        saveAsync(data);
                        Player on = Bukkit.getPlayer(data.uuid);
                        if (on != null) {
                            if (lvl > oldLevel) {
                                announceLevelUp(on, data, lvl);
                            } else {
                                on.sendMessage(MINI.deserialize("<gold>[GemSMP]</gold> <yellow>Your gem level was set to " + lvl + ".</yellow>"));
                            }
                            renderHud(on, data);
                        }
                        sender.sendMessage(MINI.deserialize("<green>Set " + data.username + " to Level " + lvl + ".</green>"));
                    }
                    case "reset" -> {
                        if (args.length < 2) {
                            sender.sendMessage(MINI.deserialize("<red>Usage: /gemadmin reset <player></red>"));
                            return true;
                        }
                        PlayerGemData data = resolveTarget(args[1]);
                        if (data == null) {
                            sender.sendMessage(MINI.deserialize("<red>Player not found.</red>"));
                            return true;
                        }
                        data.level = 1;
                        data.totalXp = 0L;
                        data.cooldowns.clear();
                        data.markDirty();
                        shields.remove(data.uuid);
                        ultimates.remove(data.uuid);
                        bloomHealExpiry.remove(data.uuid);
                        saveAsync(data);
                        Player on = Bukkit.getPlayer(data.uuid);
                        if (on != null) {
                            reapplyPassives(on, data);
                            renderHud(on, data);
                        }
                        sender.sendMessage(MINI.deserialize("<green>Reset progression for " + data.username + ".</green>"));
                    }
                    case "cooldowns" -> {
                        if (args.length < 2) {
                            sender.sendMessage(MINI.deserialize("<red>Usage: /gemadmin cooldowns <player></red>"));
                            return true;
                        }
                        PlayerGemData data = resolveTarget(args[1]);
                        if (data == null) {
                            sender.sendMessage(MINI.deserialize("<red>Player not found.</red>"));
                            return true;
                        }
                        data.cooldowns.clear();
                        data.markDirty();
                        saveAsync(data);
                        Player on = Bukkit.getPlayer(data.uuid);
                        if (on != null) {
                            renderHud(on, data);
                            on.sendMessage(MINI.deserialize("<gold>[GemSMP]</gold> <green>Your ability cooldowns were cleared.</green>"));
                        }
                        sender.sendMessage(MINI.deserialize("<green>Cleared cooldowns for " + data.username + ".</green>"));
                    }
                    case "info" -> {
                        if (args.length < 2) {
                            sender.sendMessage(MINI.deserialize("<red>Usage: /gemadmin info <player></red>"));
                            return true;
                        }
                        PlayerGemData data = resolveTarget(args[1]);
                        if (data == null) {
                            sender.sendMessage(MINI.deserialize("<red>Player not found.</red>"));
                            return true;
                        }
                        sender.sendMessage(MINI.deserialize("<gold>" + data.username + "</gold> <gray>| Gem: " + (data.gem != null ? data.gem.displayName : "None") + " | Lv." + data.level + " | XP: " + data.totalXp + "</gray>"));
                    }
                    default -> sender.sendMessage(MINI.deserialize("<red>Unknown admin subcommand.</red>"));
                }
                return true;
            }

            if (!(sender instanceof Player p)) {
                sender.sendMessage("Players only.");
                return true;
            }
            PlayerGemData data = playerCache.get(p.getUniqueId());
            if (data == null || data.gem == null) {
                p.sendMessage(MINI.deserialize("<red>You do not have an assigned gem.</red>"));
                return true;
            }
            if (args.length == 0) {
                p.sendMessage(MINI.deserialize("<gold>=== " + gemTag(data.gem) + " <gold>(" + data.gem.title + ") ===</gold>"));
                p.sendMessage(MINI.deserialize("<gray>Style:</gray> " + data.gem.style + " | <gray>Weakness:</gray> " + data.gem.weakness));
                p.sendMessage(MINI.deserialize("<gray>Level:</gray> <yellow>" + data.level + "/5</yellow> | <gray>XP:</gray> <aqua>" + data.totalXp + "</aqua>"));
                return true;
            }
            switch (args[0].toLowerCase()) {
                case "stats" -> p.sendMessage(MINI.deserialize("<gold>Gem:</gold> " + gemTag(data.gem) + " <gray>| Lv.</gray><yellow>" + data.level + "</yellow> <gray>| XP:</gray> <aqua>" + data.totalXp + (data.level < 5 ? "/" + getThreshold(data.level + 1) : " (MAX)") + "</aqua>"));
                case "abilities" -> {
                    p.sendMessage(MINI.deserialize("<gold>--- " + data.gem.displayName + " Abilities ---</gold>"));
                    p.sendMessage(MINI.deserialize("<aqua>Passive:</aqua> " + data.gem.passiveName + " - <gray>" + data.gem.passiveDesc + "</gray>"));
                    for (int s = 1; s <= 5; s++) {
                        p.sendMessage(MINI.deserialize("<yellow>[" + KEYS[s - 1] + "]</yellow> " + data.gem.getAbilityName(s) + (data.isUnlocked(s) ? " <green>(Unlocked)</green>" : " <red>(Lv." + s + ")</red>") + " <gray>- " + data.gem.getAbilityDesc(s) + "</gray>"));
                    }
                }
                case "cast" -> {
                    if (args.length < 2) {
                        p.sendMessage(MINI.deserialize("<red>Usage: /gem cast <1-5></red>"));
                        return true;
                    }
                    try {
                        int slot = Integer.parseInt(args[1]);
                        if (slot >= 1 && slot <= 5) {
                            tryCast(p, slot);
                        } else {
                            p.sendMessage(MINI.deserialize("<red>Slot must be 1-5.</red>"));
                        }
                    } catch (NumberFormatException ignored) {
                        p.sendMessage(MINI.deserialize("<red>Slot must be 1-5.</red>"));
                    }
                }
                case "guide" -> {
                    giveGuidebook(p, data);
                    p.sendMessage(MINI.deserialize("<green>Guidebook added to your inventory.</green>"));
                }
                case "help" -> p.sendMessage(MINI.deserialize("<gold>Commands:</gold> <yellow>/gem [stats|abilities|cast <1-5>|guide|help]</yellow>, <yellow>/gemlist</yellow>"));
                default -> p.sendMessage(MINI.deserialize("<red>Unknown subcommand. Try /gem help</red>"));
            }
            return true;
        }

        private PlayerGemData resolveTarget(String name) {
            Player on = Bukkit.getPlayerExact(name);
            if (on != null) return playerCache.get(on.getUniqueId());
            OfflinePlayer off = Bukkit.getOfflinePlayerIfCached(name);
            if (off != null) {
                PlayerGemData d = loadPlayer(off.getUniqueId());
                if (d != null) return d;
            }
            return loadByUsername(name);
        }

        @Override
        public @Nullable List<String> onTabComplete(@NotNull CommandSender sender, @NotNull Command cmd, @NotNull String label, @NotNull String[] args) {
            if (cmd.getName().equalsIgnoreCase("gem")) {
                if (args.length == 1) return List.of("stats", "abilities", "cast", "guide", "help");
                if (args.length == 2 && args[0].equalsIgnoreCase("cast")) return List.of("1", "2", "3", "4", "5");
            } else if (cmd.getName().equalsIgnoreCase("gemadmin") && sender.hasPermission("gemsmp.admin")) {
                if (args.length == 1) return List.of("set", "xp", "level", "reset", "cooldowns", "reload", "info");
                if (args.length == 2 && !args[0].equalsIgnoreCase("reload")) return Bukkit.getOnlinePlayers().stream().map(Player::getName).toList();
                if (args.length == 3 && args[0].equalsIgnoreCase("set")) return Arrays.stream(GemType.values()).map(g -> g.name().toLowerCase()).toList();
                if (args.length == 3 && args[0].equalsIgnoreCase("level")) return List.of("1", "2", "3", "4", "5");
            }
            return List.of();
        }
    }

    // ==================== INNER DATA TYPES & 20-GEM ROSTER ====================

    private record BlockKey(UUID worldId, int x, int y, int z) {
        static BlockKey of(Block b) {
            return new BlockKey(b.getWorld().getUID(), b.getX(), b.getY(), b.getZ());
        }
    }

    private record PlayerSnapshot(UUID uuid, String username, @Nullable String gemName,
                                  int level, long totalXp, String cooldowns,
                                  boolean firstJoinComplete, long seq, @Nullable PlayerGemData source) {}

    private record ShieldState(double red, double projRed, double reflect, boolean burn, boolean chill,
                               boolean shock, boolean thorn, boolean statusImmune, boolean absorbFall, long expiresAt) {}

    private record UltimateState(GemType gem, long expiresAt) {}

    private static final class PlayerGemData {
        final UUID uuid;
        String username;
        GemType gem;
        int level;
        long totalXp;
        final Map<Integer, Long> cooldowns;
        boolean firstJoinComplete;
        private final AtomicLong changeSeq = new AtomicLong(0);
        private final AtomicLong savedSeq = new AtomicLong(0);

        PlayerGemData(UUID uuid, String username, GemType gem, int level, long totalXp, Map<Integer, Long> cooldowns, boolean firstJoinComplete) {
            this.uuid = uuid;
            this.username = username;
            this.gem = gem;
            this.level = Math.clamp(level, 1, 5);
            this.totalXp = Math.max(0L, totalXp);
            this.cooldowns = new ConcurrentHashMap<>(cooldowns);
            this.firstJoinComplete = firstJoinComplete;
        }

        void markDirty() { changeSeq.incrementAndGet(); }
        boolean isDirty() { return changeSeq.get() > savedSeq.get(); }
        void markSaved(long seq) { savedSeq.accumulateAndGet(seq, Math::max); }

        PlayerSnapshot snapshot(GemSMP plugin) {
            return new PlayerSnapshot(
                uuid,
                username,
                gem == null ? null : gem.name(),
                level,
                totalXp,
                plugin.serializeCooldowns(cooldowns),
                firstJoinComplete,
                changeSeq.get(),
                this
            );
        }

        boolean isUnlocked(int slot) { return gem != null && slot >= 1 && slot <= 5 && level >= slot; }
    }

    public enum GemType {
        EMBER("Ember", "Fire Master", "Damage & Fire Resistance", "Water-themed abilities", "#FF5511", Color.fromRGB(255, 85, 17), "\uE001", "\uD83D\uDD25",
            "Flame Body", "Reduces fire and lava damage automatically.",
            "Flame Spark", "Fire projectile that damages and ignites.", "Blazing Dash", "Dash leaving a flame trail.",
            "Flame Armor", "Protective flames burning attackers.", "Inferno Strike", "Fiery radial explosion.", "Phoenix Rebirth", "Phoenix form with flame burst."),
        TIDE("Tide", "Ocean Master", "Control & Defence", "Long-range kiting", "#1E6BFF", Color.fromRGB(30, 107, 255), "\uE002", "\uD83C\uDF0A",
            "Water Soul", "Grants underwater breathing.",
            "Water Pulse", "Water bolt pushing foes away.", "Tidal Dash", "Water-powered dash.",
            "Ocean Shield", "Water barrier reducing damage.", "Tsunami Wave", "Advancing sweeping water wave.", "Ocean's Blessing", "Boosted swim, resistance & Tide attacks."),
        GALE("Gale", "Wind Master", "Mobility & Displacement", "Lower direct defensive bulk", "#7BFF9A", Color.fromRGB(123, 255, 154), "\uE003", "\uD83C\uDF2A",
            "Lightweight", "Reduces fall damage automatically.",
            "Wind Burst", "Cone blast pushing enemies back.", "Wind Dash", "Fast aerial dash.",
            "Air Shield", "Wind barrier cutting projectile damage.", "Cyclone Strike", "Moving pulling wind vortex.", "Sky Dominance", "Aerial mobility and boosted wind."),
        TERRA("Terra", "Earth Master", "Defence & Ground Attacks", "Slower movement", "#7D522D", Color.fromRGB(125, 82, 45), "\uE004", "\uD83E\uDEA8",
            "Earth Skin", "Small passive damage reduction.",
            "Stone Pulse", "Ground shockwave damaging nearby foes.", "Earth Leap", "Upward burst with landing slam.",
            "Stone Armor", "Heavy earth protection.", "Earthquake", "Multi-pulse seismic tremor.", "Earth's Guardian", "Guardian state with stun pulses."),
        FROST("Frost", "Ice Master", "Slowing & Area Control", "High-mobility escapes", "#66E0FF", Color.fromRGB(102, 224, 255), "\uE005", "\u2744",
            "Frozen Heart", "Protects against freezing.",
            "Ice Shard", "Chilling ice projectile.", "Frozen Dash", "Dash leaving an icy trail.",
            "Ice Armor", "Ice shell chilling attackers.", "Blizzard", "Slowing snowstorm zone.", "Absolute Zero", "Heavy frost control dome."),
        VOLT("Volt", "Electricity Master", "Fast Attacks & Disruption", "Limited defensive sustain", "#FFE033", Color.fromRGB(255, 224, 51), "\uE006", "\u26A1",
            "Static Charge", "Periodic movement speed proc on hit.",
            "Electric Bolt", "Fast chaining lightning bolt.", "Lightning Dash", "Instant electrical blink.",
            "Electric Cage", "Electrified perimeter slowing foes.", "Thunderstorm", "Calls lightning onto marked area.", "Overload", "Boosts speed, haste, and Volt power."),
        BLOOM("Bloom", "Flower Master", "Healing & Support", "Lower burst damage", "#FF77CC", Color.fromRGB(255, 119, 204), "\uE007", "\uD83C\uDF38",
            "Natural Recovery", "Slow health recovery out of combat.",
            "Petal Burst", "3-petal spread attack.", "Nature Dash", "Dash granting brief regeneration.",
            "Bloom Shield", "Flower barrier that heals over time.", "Thorn Burst", "Radial burst weakening enemies.", "Eternal Bloom", "Healing sanctuary for you and allies."),
        SHADOW("Shadow", "Darkness Master", "Stealth & Teleportation", "Brightly lit areas", "#7A2BE2", Color.fromRGB(122, 43, 226), "\uE008", "\uD83C\uDF11",
            "Shadow Affinity", "Speed bonus in dark surroundings.",
            "Shadow Bolt", "Dark projectile blinding targets.", "Shadow Step", "Short safe line-of-sight teleport.",
            "Dark Shield", "Shadow barrier with brief stealth.", "Nightfall", "Zone of darkness and slowness.", "Phantom Form", "Enhanced stealth, speed & protection."),
        PRISM("Prism", "Light Master", "Ranged Attacks & Detection", "Needs good positioning", "#FFBBFF", Color.fromRGB(255, 187, 255), "\uE009", "\uD83C\uDF08",
            "Light Sight", "Reveals nearby hostile mobs.",
            "Prism Beam", "Focused piercing light laser.", "Light Dash", "Flash dash blinding nearby foes.",
            "Crystal Shield", "Reflective light barrier.", "Rainbow Burst", "8-ray radial prism burst.", "Prismatic Barrier", "Protective dome revealing enemies."),
        SOLAR("Solar", "Sun Master", "Daytime Combat", "Inactive passive at night", "#FFB700", Color.fromRGB(255, 183, 0), "\uE00A", "\u2600",
            "Sun Blessing", "+5% speed and cooldown recovery by day.",
            "Sun Spark", "Explosive solar projectile.", "Solar Dash", "Radiant dash cleansing slows.",
            "Sun Armor", "Solar armor scorching attackers.", "Solar Flare", "Blinding solar burst.", "Supernova", "Massive solar ring blast & surge."),
        LUNAR("Lunar", "Moon Master", "Nighttime Combat", "Inactive passive by day", "#A8C8FF", Color.fromRGB(168, 200, 255), "\uE00B", "\uD83C\uDF19",
            "Moon Blessing", "+5% speed and cooldown recovery by night.",
            "Moon Bolt", "Lunar projectile highlighting targets.", "Moon Step", "Silent lunar teleport.",
            "Lunar Shield", "Cleansing moon barrier.", "Moonfall", "Delayed lunar strike at target.", "Eclipse", "Eclipse zone empowering lunar powers."),
        STORM("Storm", "Storm Master", "Area Control", "Enemies leaving storm zones", "#4E78A0", Color.fromRGB(78, 120, 160), "\uE00C", "\u26C8",
            "Storm Sense", "Detects nearby hostile mobs.",
            "Storm Pulse", "Electrical wind push.", "Storm Dash", "Dash knocking foes aside.",
            "Storm Guard", "Static barrier shocking attackers.", "Tempest", "Moving storm pulling enemies.", "Eye of the Storm", "Large storm arena boosting Storm."),
        CRYSTAL("Crystal", "Crystal Master", "Defensive & Explosive", "Slower pursuit", "#8F5BFF", Color.fromRGB(143, 91, 255), "\uE00D", "\uD83D\uDC8E",
            "Crystal Skin", "Small passive damage reduction.",
            "Crystal Shard", "High-velocity crystal shot.", "Crystal Dash", "Dash damaging enemies passed.",
            "Crystal Armor", "Shell granting absorption hearts.", "Crystal Explosion", "Delayed crystal burst.", "Diamond Fortress", "Temporary reversible crystal fortress."),
        VENOM("Venom", "Poison Master", "Damage Over Time & Denial", "Status-immune targets", "#38D138", Color.fromRGB(56, 209, 56), "\uE00E", "\u2620",
            "Toxic Resistance", "Reduces harmful potion durations by 30%.",
            "Venom Bolt", "Poisoning toxic projectile.", "Toxic Dash", "Dash poisoning enemies near trail.",
            "Venom Guard", "Temporary immunity to harmful effects.", "Toxic Cloud", "Lingering poison cloud.", "Toxic Dominion", "Large poison & wither zone."),
        SPIRIT("Spirit", "Soul Master", "Detection & Mobility", "Lower direct bulk", "#99FFF2", Color.fromRGB(153, 255, 242), "\uE00F", "\uD83D\uDC7B",
            "Soul Sense", "Detects nearby players within range.",
            "Spirit Orb", "Life-stealing soul projectile.", "Spirit Step", "Spectral teleport with speed boost.",
            "Soul Shield", "Protective spirit barrier.", "Soul Wave", "Wave damaging and revealing foes.", "Spirit Ascension", "Ascended speed, bulk & life-drain."),
        METAL("Metal", "Metal Master", "Heavy Defence", "Lower mobility", "#C8D2DC", Color.fromRGB(200, 210, 220), "\uE010", "\u2692",
            "Heavy Frame", "Reduces incoming knockback.",
            "Metal Shard", "Heavy armor-piercing shard.", "Iron Dash", "Heavy ram-dash with knockback.",
            "Steel Armor", "Heavy damage reduction.", "Metal Storm", "5-wave metal shard volley.", "Titanium Fortress", "Temporary reversible iron fortress."),
        ECHO("Echo", "Sound Master", "Detection & Disruption", "Shorter range than Prism", "#3D66B8", Color.fromRGB(61, 102, 184), "\uE011", "\uD83D\uDD0A",
            "Sonar Sense", "Detects nearby moving entities.",
            "Sound Pulse", "Obstacle-piercing sound cone.", "Sonic Dash", "Sonic burst knocking foes back.",
            "Echo Shield", "Barrier chilling melee attackers.", "Sonic Boom", "Heavy sonic blast & knockback.", "Resonance", "Disrupting pulsing sonic field."),
        AQUA("Aqua", "Bubble Master", "Underwater Mobility & Defence", "Weaker on dry land", "#2CE6FF", Color.fromRGB(44, 230, 255), "\uE012", "\uD83E\uDEE7",
            "Water Adaptation", "Improves swimming speed.",
            "Bubble Blast", "Lifting bubble projectile.", "Bubble Dash", "Protected bubble dash.",
            "Aqua Shield", "Bubble barrier restoring oxygen.", "Tidal Explosion", "Water burst boosted when wet.", "Abyssal Protection", "Deep-sea defense and swift swim."),
        NATURE("Nature", "Forest Master", "Root Control & Area Defence", "Barren environments", "#228B22", Color.fromRGB(34, 139, 34), "\uE013", "\uD83C\uDF3F",
            "Green Heart", "Speed bonus on natural terrain.",
            "Leaf Blade", "Sharp magical leaf shot.", "Forest Dash", "Dash boosted on natural ground.",
            "Nature Shield", "Thorn-reflecting bark barrier.", "Root Burst", "Roots immobilizing nearby enemies.", "Forest Guardian", "Allied defense & regen sanctuary."),
        COSMIC("Cosmic", "Space Master", "Gravity & Space Control", "Long cooldowns", "#B042FF", Color.fromRGB(176, 66, 255), "\uE014", "\uD83C\uDF0C",
            "Low Gravity", "Reduces fall damage automatically.",
            "Star Bolt", "Pulling starlight projectile.", "Gravity Dash", "Low-gravity dash with slow fall.",
            "Cosmic Shield", "Barrier absorbing fall damage.", "Meteor Pulse", "Calls down a meteor strike.", "Cosmic Singularity", "Black-hole vortex pulling enemies.");

        final String displayName, title, style, weakness, hex, fontIcon, emoji, passiveName, passiveDesc;
        final Color color;
        final String[] names, descs;

        GemType(String displayName, String title, String style, String weakness, String hex, Color color, String fontIcon, String emoji,
                String passiveName, String passiveDesc,
                String n1, String d1, String n2, String d2, String n3, String d3, String n4, String d4, String n5, String d5) {
            this.displayName = displayName; this.title = title; this.style = style; this.weakness = weakness;
            this.hex = hex; this.color = color; this.fontIcon = fontIcon; this.emoji = emoji;
            this.passiveName = passiveName; this.passiveDesc = passiveDesc;
            this.names = new String[]{n1, n2, n3, n4, n5};
            this.descs = new String[]{d1, d2, d3, d4, d5};
        }

        String icon(boolean useCustom) { return useCustom ? fontIcon : emoji; }
        String tag(boolean useCustom) { return "<white>" + icon(useCustom) + "</white> <" + hex + ">" + displayName + "</" + hex + ">"; }
        String getAbilityName(int slot) { return names[Math.clamp(slot - 1, 0, 4)]; }
        String getAbilityDesc(int slot) { return descs[Math.clamp(slot - 1, 0, 4)]; }

        static GemType fromInput(String in) {
            if (in == null) return null;
            for (GemType g : values()) if (g.name().equalsIgnoreCase(in.trim()) || g.displayName.equalsIgnoreCase(in.trim())) return g;
            return null;
        }
    }
                                 }
