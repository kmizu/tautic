package tautic.runtime;

import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.DirectoryStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Collections;

/** The requests of {@code Host.taut}, shared by {@code tautic run} and compiled JARs. */
public final class HostOps {
  private static final String[] DONE = {};
  private static volatile int exitCode;

  private HostOps() {}

  public static int exitCode() { return exitCode; }

  /** The strings of the reply, or null for a failure. The caller reads standard input itself. */
  public static String[] request(String op, String... args) {
    try {
      switch (op) {
        case "PrintError": {
          System.out.flush();
          new PrintStream(System.err, true, StandardCharsets.UTF_8).println(args[0]);
          return DONE;
        }
        case "SetExitCode": {
          int code = Integer.parseInt(args[0]);
          if (code < 0 || code > 255) return null;
          exitCode = code;
          return DONE;
        }
        case "GetEnv": {
          String value = System.getenv(args[0]);
          return value == null ? null : new String[] { value };
        }
        case "Now":
          return new String[] { Long.toString(System.currentTimeMillis()) };
        case "AppendFile": {
          Path path = Path.of(args[0]);
          Path parent = path.toAbsolutePath().getParent();
          if (parent != null) Files.createDirectories(parent);
          Files.writeString(path, args[1], StandardOpenOption.CREATE, StandardOpenOption.APPEND);
          return DONE;
        }
        case "DeleteFile":
          if (args[0].isEmpty()) return null;
          Files.delete(Path.of(args[0]));
          return DONE;
        case "ListFiles": {
          if (args[0].isEmpty()) return null;
          ArrayList<byte[]> names = new ArrayList<>();
          try (DirectoryStream<Path> entries = Files.newDirectoryStream(Path.of(args[0]))) {
            for (Path p : entries) names.add(p.getFileName().toString().getBytes(StandardCharsets.UTF_8));
          }
          // The order of the UTF-8 bytes, as in native programs.
          Collections.sort(names, java.util.Arrays::compareUnsigned);
          return names.stream().map(b -> new String(b, StandardCharsets.UTF_8)).toArray(String[]::new);
        }
        default:
          return null;
      }
    } catch (Exception e) {
      return null;
    }
  }
}
