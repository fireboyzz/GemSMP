import javax.imageio.ImageIO;
import java.awt.image.BufferedImage;
import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.security.MessageDigest;
import java.util.*;
import java.util.zip.ZipEntry;
import java.util.zip.ZipOutputStream;

public class GenerateGemPack {

    private static final String[] SHAPE_DROP = {
        ".......OO.......",
        "......OMMO......",
        ".....OMLLMO.....",
        "....OMWAAAMO....",
        "...OMLLAALMMO...",
        "..OMMLAAAAMMMO..",
        "..OMMLAWAAMMDO..",
        "..OMMAAWWAAADO..",
        "..ODMMAAAAMMDO..",
        "...ODMMMMMMDO...",
        "...ODMMAAAMDO...",
        "....ODDDDDDO....",
        ".....ODDDDO.....",
        "......OOOO......",
        "................",
        "................"
    };

    private static final String[] SHAPE_TIDE = {
        ".......OO.......",
        "......OLLO......",
        ".....OLWLLO.....",
        "....OLWMMLLO....",
        "...OMMMAAAMMO...",
        "..OMAAWWWWAAAO..",
        "..OLAAAMMMAAAO..",
        "..OMMAAWWAAAMO..",
        "..ODMMAAAAMMDO..",
        "...ODMMMMMMDO...",
        "...ODDDAAADDO...",
        "....ODDDDDDO....",
        ".....ODDDDO.....",
        "......OOOO......",
        "................",
        "................"
    };

    private static final String[] SHAPE_GALE = {
        "................",
        "....OOOOOOOO....",
        "..OOLLLLLLLLOO..",
        ".OLWWMMMMMMLLDO.",
        ".OLWAAWWWWAAAMO.",
        ".OMAAAMMMMAAAMO.",
        ".OMAMMMAAAMMMDO.",
        ".OMMMAWWWWAMMDO.",
        ".ODMMAAWWAAMMDO.",
        ".ODMMAAAAAMMMDO.",
        "..ODMMMMMMMDDO..",
        "..ODDMMMMMDDDO..",
        "...OODDDDDDOO...",
        ".....OOOOOO.....",
        "................",
        "................"
    };

    private static final String[] SHAPE_TERRA = {
        "................",
        ".....OOOOOO.....",
        "...OOLLLLLLOO...",
        "..OLLWWMMMMMDO..",
        ".OLWMMAAAMMMMDO.",
        ".OLMMAAAAAMMMDO.",
        ".OMMAAAAAAAAMDO.",
        ".OMMMMAAAMMMMDO.",
        ".ODMMMMMMMMMMDO.",
        ".ODDDMMMMMMMDDO.",
        "..ODDDDDDDDDDO..",
        "...ODDDDDDDDO...",
        "....OOOOOOOO....",
        "................",
        "................",
        "................"
    };

    private static final String[] SHAPE_FROST = {
        ".......OO.......",
        "......OLLO......",
        "..O...OLWO...O..",
        ".OLOO.OLLO.OOLO.",
        "..OLLOAWWAOLLO..",
        "...OLLWWWWLLO...",
        ".OOLAAWWWWAAOLO.",
        "OLWWWWWWWWWWWLLO",
        ".OOLAAWWWWAAODO.",
        "...ODWWAAWWDO...",
        "..ODDOAWWAODDO..",
        ".ODOO.ODDO.OODO.",
        "..O...ODDO...O..",
        "......ODDO......",
        ".......OO.......",
        "................"
    };

    private static final String[] SHAPE_BOLT = {
        ".......OOOO.....",
        "......OLLLLOO...",
        ".....OLWWLLLO...",
        "....OLWWMMAAO...",
        "...OLMMAAAAAO...",
        "..OLMMAWWWAAO...",
        "..OMAAWWWWAAOO..",
        "...OOOAAWWWWAMO.",
        ".....OAAWWAAADO.",
        "....OLMAAAMMDDO.",
        "...OLMAAAMDDDO..",
        "...OMAAADDDO....",
        "..OMAAADDO......",
        "..OAADDO........",
        "..OOOO..........",
        "................"
    };

    private static final String[] SHAPE_BLOOM = {
        ".....OOOOOO.....",
        "....OLLWWLLO....",
        ".OOOOLLLLLLOOOO.",
        "OLLWWMMAAAMMLLDO",
        "OLWMMMAAAAAMMMDO",
        ".OMMMAAWWAAAMDO.",
        "..OMMAAWWAAADO..",
        "..OMMMAAAAMMDO..",
        ".OMMMMMAAAMMMDO.",
        "OLMMMMDDDDMMMMDO",
        "ODDMMDO..ODMMMDO",
        ".OOOOO....OOOOO.",
        "................",
        "................",
        "................",
        "................"
    };

    private static final String[] SHAPE_ORB = {
        "................",
        ".....OOOOOO.....",
        "...OOLLLLLLOO...",
        "..OLLWMMMMLLDO..",
        "..OLWWMMAAAADO..",
        ".OLWMMMAAWWAMDO.",
        ".OLMMMAAWWWAMDO.",
        ".OMMMAAAWWWAMDO.",
        ".OMMMMAAAAMMMDO.",
        ".ODMMMMAAAMMMDO.",
        "..ODMMMMMMMDDO..",
        "..ODDMMMMMDDDO..",
        "...OODDDDDDOO...",
        ".....OOOOOO.....",
        "................",
        "................"
    };

    private static final String[] SHAPE_DIAMOND = {
        ".......OO.......",
        "......OLLO......",
        ".....OLWLLO.....",
        "....OLWMMLLO....",
        "...OLMMAAAMMO...",
        "..OLMMAWWAMMDO..",
        ".OLMMAAWWAAAMDO.",
        ".OMMAAWWWWAAADO.",
        ".ODMMAAWWAAAMDO.",
        "..ODMMAAAAMMDO..",
        "...ODMMMMMMDO...",
        "....ODMMMMDO....",
        ".....ODDDDO.....",
        "......ODDO......",
        ".......OO.......",
        "................"
    };

    private static final String[] SHAPE_SUN = {
        ".......OO.......",
        "..O....AA....O..",
        "...O..OLLO..O...",
        "....OOLWWLOO....",
        "...OLWWAAWWLO...",
        "..OLWAAWWAAWLO..",
        ".AOLAAWWWWAAOLA.",
        "OAOAAWWWWWWAAOAO",
        ".AOLAAWWWWAAOLA.",
        "..ODMAAWWAAADO..",
        "...ODMAAAAMDO...",
        "....OODDDDOO....",
        "...O..ODDO..O...",
        "..O....AA....O..",
        ".......OO.......",
        "................"
    };

    private static final String[] SHAPE_MOON = {
        "................",
        "......OOOOO.....",
        "....OOLLLLLOO...",
        "...OLLWMMLLOO...",
        "..OLWWMMDO......",
        ".OLWMMMDO...A...",
        ".OLMMMDO...AWA..",
        ".OMMMMDO....A...",
        ".OMMMMDO........",
        ".ODMMMMDO.......",
        "..ODMMMMDO......",
        "...ODMMMMDOOO...",
        "....OODDDDDDOO..",
        "......OOOOOOO...",
        "................",
        "................"
    };

    private static final String[] SHAPE_HEX = {
        "................",
        "....OOOOOOOO....",
        "...OLLLLLLLLO...",
        "..OLLLMMMMLLDO..",
        ".OLWWMMAAAAMMMO.",
        ".OLWMMAAWWAAAMO.",
        ".OLMMAAWWWWAAAO.",
        ".OMMMAAAWWAAADO.",
        ".OMMMMAAAAAADDO.",
        ".ODMMMMMMMDDDDO.",
        "..ODDDDDDDDDDO..",
        "...ODDDDDDDDO...",
        "....OOOOOOOO....",
        "................",
        "................",
        "................"
    };

    private static final String[] SHAPE_VENOM = {
        "................",
        "....OOOOOOOO....",
        "...OLLLLLLLLO...",
        "..OLWWMMMMLLDO..",
        "..OLMMAAAAAMDO..",
        "..OMMAAOOAAADO..",
        "..OMMAOAOAAADO..",
        "...OMAAAAAAAO...",
        "....ODMMMMDO....",
        "....ODADADDO....",
        "....ODDDDDDO....",
        ".....OOOOOO.....",
        ".......AA.......",
        ".......AA.......",
        "................",
        "................"
    };

    private static final String[] SHAPE_SPIRIT = {
        ".......OO.......",
        "......OLLO......",
        ".....OLWLLO.....",
        "....OLWMMLLO....",
        "...OLMMWWMMMO...",
        "..OLMMWWWWMMDO..",
        "..OMMWOAAOWMDO..",
        "..OMMWAAAAWMDO..",
        "..OMMMWWWWMMDO..",
        "..ODMMMMMMMMDO..",
        "...ODMMMMMMDO...",
        "...ODMOOMMODO...",
        "....ODO..ODO....",
        ".....O....O.....",
        "................",
        "................"
    };

    private static final String[] SHAPE_ECHO = {
        "................",
        ".....OOOOOO.....",
        "...OOLLLLLLOO...",
        "..OLLWMMMMLLDO..",
        ".OLWMAOOOOAAMDO.",
        ".OLMAOMMMMOAAMO.",
        ".OMMAOAWWAOAMDO.",
        ".OMMAOWWWWOAMDO.",
        ".OMMAOMMMMOAMDO.",
        ".ODMAOOOOOOAMDO.",
        "..ODMMAAAAMMDO..",
        "..ODDMMMMMDDDO..",
        "...OODDDDDDOO...",
        ".....OOOOOO.....",
        "................",
        "................"
    };

    private static final String[] SHAPE_NATURE = {
        "................",
        "........OOOOOO..",
        "......OOLLLLLOO.",
        "....OOLWMMMMLLO.",
        "...OLWWMMAAAMMO.",
        "..OLWMMAAWWAMMO.",
        "..OMMMAAWWAMMDO.",
        "..OMMMAAWMMMDO..",
        "..ODMMAAWMMMDO..",
        "...ODMAAMMMDO...",
        "...ODDAMMMDO....",
        "..OAAODDDDO.....",
        ".OAAOOOOOO......",
        ".OO.............",
        "................",
        "................"
    };

    private static final String[] SHAPE_COSMIC = {
        "................",
        "..........OOO...",
        ".....OOOOOAAAO..",
        "...OOLLLLLOAAO..",
        "..OLLWMMMLOAO...",
        ".OLWWMMAAWAAO...",
        ".OLWMMAAWWAMO...",
        ".OMMMAAWWWMMO...",
        ".OMMAAAWMMMDO...",
        ".OAAAMMMMMDDO...",
        "OAAOODDDDDDO....",
        "OAAOOOOOOO......",
        ".OOO............",
        "................",
        "................",
        "................"
    };

    private static final String[] SHAPE_BOOK = {
        "................",
        "...OOOOOOOOOO...",
        "..OLLMMMMMMMDO..",
        "..OLWMMAAAMMDO..",
        "..OLMMAWWAMMDO..",
        "..OLMMAAWWMMDO..",
        "..OLMMMAAAMMDO..",
        "..OLMMMMMMMMDO..",
        "..OLMMMMMMMMDO..",
        "..OLMMMMMMMMDO..",
        "..OLMMMMMMMMDO..",
        "..ODDDDDDDDDDO..",
        "..OWWWWWWWWWDO..",
        "...OOOOOOOOOO...",
        "................",
        "................"
    };

    private record GemSpec(String id, String[] shape, int outline, int dark, int main, int light, int accent) {}

    private static final List<GemSpec> GEMS = List.of(
        new GemSpec("ember",   SHAPE_DROP,    0x3B0A00, 0xA82000, 0xFF5511, 0xFF9944, 0xFFE066),
        new GemSpec("tide",    SHAPE_TIDE,    0x031940, 0x0B3FA3, 0x1E6BFF, 0x6AA3FF, 0xBDF2FF),
        new GemSpec("gale",    SHAPE_GALE,    0x0E3D22, 0x2FA35B, 0x7BFF9A, 0xB8FFCC, 0xF0FFF4),
        new GemSpec("terra",   SHAPE_TERRA,   0x2B190B, 0x54351B, 0x7D522D, 0xB07D4F, 0x59C959),
        new GemSpec("frost",   SHAPE_FROST,   0x07364A, 0x1E8BB8, 0x66E0FF, 0xB5F3FF, 0xFFFFFF),
        new GemSpec("volt",    SHAPE_BOLT,    0x3D2E00, 0xB89100, 0xFFE033, 0xFFF285, 0xFFFFFF),
        new GemSpec("bloom",   SHAPE_BLOOM,   0x470E34, 0xB83288, 0xFF77CC, 0xFFB8E6, 0xFFE875),
        new GemSpec("shadow",  SHAPE_ORB,     0x17042B, 0x42117A, 0x7A2BE2, 0xAD75FF, 0xE6B8FF),
        new GemSpec("prism",   SHAPE_DIAMOND, 0x3D1247, 0xB84BB8, 0xFFBBFF, 0xFFE0FF, 0x7CF7FF),
        new GemSpec("solar",   SHAPE_SUN,     0x452200, 0xB86E00, 0xFFB700, 0xFFDF6B, 0xFFF5B8),
        new GemSpec("lunar",   SHAPE_MOON,    0x132040, 0x4E6FA8, 0xA8C8FF, 0xDCEBFF, 0xFFF7B2),
        new GemSpec("storm",   SHAPE_BOLT,    0x0E1B2B, 0x294866, 0x4E78A0, 0x8FB7DE, 0xFFF066),
        new GemSpec("crystal", SHAPE_DIAMOND, 0x240C4A, 0x5428B0, 0x8F5BFF, 0xC6A8FF, 0xF4EBFF),
        new GemSpec("venom",   SHAPE_VENOM,   0x093309, 0x1D801D, 0x38D138, 0x86F586, 0xD9FF33),
        new GemSpec("spirit",  SHAPE_SPIRIT,  0x0B3B38, 0x2FA398, 0x99FFF2, 0xD4FFFA, 0xFFFFFF),
        new GemSpec("metal",   SHAPE_HEX,     0x232930, 0x6E7985, 0xC8D2DC, 0xEDF2F7, 0x9AD8FF),
        new GemSpec("echo",    SHAPE_ECHO,    0x08132B, 0x1D376E, 0x3D66B8, 0x6F99EB, 0x38F2E6),
        new GemSpec("aqua",    SHAPE_DROP,    0x043540, 0x0EA5BF, 0x2CE6FF, 0x99F3FF, 0xFFFFFF),
        new GemSpec("nature",  SHAPE_NATURE,  0x082B08, 0x155915, 0x228B22, 0x5EC95E, 0xFFB8E6),
        new GemSpec("cosmic",  SHAPE_COSMIC,  0x21053B, 0x6215A8, 0xB042FF, 0xD79EFF, 0xFFEC85)
    );

    public static void main(String[] args) throws Exception {
        System.setProperty("java.awt.headless", "true");

        Path outRoot = args.length > 0 ? Path.of(args[0]) : Path.of(".");
        Path root = outRoot.resolve("GemSMP-Pack");
        Path fontTexDir = root.resolve("assets/gemsmp/textures/font");
        Path itemTexDir = root.resolve("assets/gemsmp/textures/item");
        Path modelsDir  = root.resolve("assets/gemsmp/models/item");
        Path itemsDir   = root.resolve("assets/gemsmp/items");
        Path fontDefDir = root.resolve("assets/minecraft/font");

        Files.createDirectories(fontTexDir);
        Files.createDirectories(itemTexDir);
        Files.createDirectories(modelsDir);
        Files.createDirectories(itemsDir);
        Files.createDirectories(fontDefDir);

        // 1. pack.mcmeta
        Files.writeString(root.resolve("pack.mcmeta"), """
            {
              "pack": {
                "pack_format": 64,
                "description": "GemSMP v2.0 Custom Textures"
              }
            }
            """, StandardCharsets.UTF_8);

        // 2. pack.png (64x64 crisp upscaled emblem)
        BufferedImage icon16 = renderSprite(SHAPE_DIAMOND, 0x240C4A, 0x5428B0, 0x8F5BFF, 0xC6A8FF, 0x4CEBFF);
        ImageIO.write(scaleNearest(icon16, 4), "PNG", root.resolve("pack.png").toFile());

        // 3. All 20 Gem PNGs + Font JSON + Item Models
        StringBuilder fontJson = new StringBuilder("{\n  \"providers\": [\n");
        for (int i = 0; i < GEMS.size(); i++) {
            GemSpec g = GEMS.get(i);
            BufferedImage img = renderSprite(g.shape(), g.outline(), g.dark(), g.main(), g.light(), g.accent());
            ImageIO.write(img, "PNG", fontTexDir.resolve(g.id() + ".png").toFile());
            ImageIO.write(img, "PNG", itemTexDir.resolve(g.id() + ".png").toFile());
            writeItemJson(itemsDir, modelsDir, g.id());

            String unicode = String.format(Locale.ROOT, "\\u%04X", 0xE001 + i);
            fontJson.append("""
                    {
                      "type": "bitmap",
                      "file": "gemsmp:font/%s.png",
                      "ascent": 7,
                      "height": 8,
                      "chars": ["%s"]
                    }%s
                """.formatted(g.id(), unicode, (i + 1 < GEMS.size() ? "," : "")));
        }
        fontJson.append("  ]\n}\n");
        Files.writeString(fontDefDir.resolve("default.json"), fontJson.toString(), StandardCharsets.UTF_8);

        // 4. Guidebook custom texture + model
        BufferedImage bookImg = renderSprite(SHAPE_BOOK, 0x2A143D, 0x4A2370, 0x6F3CA3, 0x9F6BE0, 0x4CEBFF);
        ImageIO.write(bookImg, "PNG", itemTexDir.resolve("guidebook.png").toFile());
        writeItemJson(itemsDir, modelsDir, "guidebook");

        // 5. Zip pack & print SHA-1
        Path zipPath = outRoot.resolve("GemSMP-Pack.zip");
        zipFolder(root, zipPath);
        String sha1 = sha1Hex(zipPath);

        System.out.println("Generated pack at: " + zipPath.toAbsolutePath());
        System.out.println("SHA-1: " + sha1);
    }

    private static BufferedImage renderSprite(String[] rows, int outline, int dark, int main, int light, int accent) {
        BufferedImage img = new BufferedImage(16, 16, BufferedImage.TYPE_INT_ARGB);
        for (int y = 0; y < 16; y++) {
            String row = rows[y];
            for (int x = 0; x < 16; x++) {
                int argb = switch (row.charAt(x)) {
                    case 'O' -> 0xFF000000 | outline;
                    case 'D' -> 0xFF000000 | dark;
                    case 'M' -> 0xFF000000 | main;
                    case 'L' -> 0xFF000000 | light;
                    case 'A' -> 0xFF000000 | accent;
                    case 'W' -> 0xFFFFFFFF;
                    default  -> 0x00000000;
                };
                img.setRGB(x, y, argb);
            }
        }
        return img;
    }

    private static BufferedImage scaleNearest(BufferedImage src, int factor) {
        int w = src.getWidth() * factor, h = src.getHeight() * factor;
        BufferedImage out = new BufferedImage(w, h, BufferedImage.TYPE_INT_ARGB);
        for (int y = 0; y < h; y++) {
            for (int x = 0; x < w; x++) {
                out.setRGB(x, y, src.getRGB(x / factor, y / factor));
            }
        }
        return out;
    }

    private static void writeItemJson(Path itemsDir, Path modelsDir, String id) throws IOException {
        Files.writeString(itemsDir.resolve(id + ".json"), """
            {
              "model": {
                "type": "minecraft:model",
                "model": "gemsmp:item/%s"
              }
            }
            """.formatted(id), StandardCharsets.UTF_8);

        Files.writeString(modelsDir.resolve(id + ".json"), """
            {
              "parent": "minecraft:item/generated",
              "textures": {
                "layer0": "gemsmp:item/%s"
              }
            }
            """.formatted(id), StandardCharsets.UTF_8);
    }

    private static void zipFolder(Path sourceDir, Path zipFile) throws IOException {
        try (ZipOutputStream zos = new ZipOutputStream(Files.newOutputStream(zipFile))) {
            Files.walk(sourceDir).filter(Files::isRegularFile).forEach(file -> {
                String entryName = sourceDir.relativize(file).toString().replace('\\', '/');
                try {
                    zos.putNextEntry(new ZipEntry(entryName));
                    Files.copy(file, zos);
                    zos.closeEntry();
                } catch (IOException e) {
                    throw new UncheckedIOException(e);
                }
            });
        }
    }

    private static String sha1Hex(Path file) throws Exception {
        MessageDigest md = MessageDigest.getInstance("SHA-1");
        try (InputStream in = Files.newInputStream(file)) {
            byte[] buf = new byte[8192];
            int n;
            while ((n = in.read(buf)) > 0) md.update(buf, 0, n);
        }
        StringBuilder sb = new StringBuilder();
        for (byte b : md.digest()) sb.append(String.format("%02x", b));
        return sb.toString();
    }
                                            }
