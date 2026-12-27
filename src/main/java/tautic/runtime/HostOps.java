package tautic.runtime;

import java.io.BufferedInputStream;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.io.PrintStream;
import java.math.BigInteger;
import java.nio.ByteBuffer;
import java.nio.channels.Channels;
import java.nio.channels.FileChannel;
import java.nio.charset.StandardCharsets;
import java.nio.file.DirectoryStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.nio.file.StandardOpenOption;
import java.security.SecureRandom;
import java.util.ArrayList;
import java.util.Collections;

/** The requests of {@code Host.taut}, shared by {@code tautic run} and compiled JARs. */
public final class HostOps {
  private static volatile int exitCode;

  private HostOps() {}

  public static int exitCode() { return exitCode; }

  /** The reason for a failure, a list of texts, bytes or the results of a C function. The others are null.
   *  Such a result is a {@code BigInteger}, a {@code String}, a {@code byte[]} or null. */
  public record Reply(String failure, String[] texts, byte[] data, Object[] values) {
    public static Reply failed(String reason) { return new Reply(reason, null, null, null); }
    public static Reply of(String... texts) { return new Reply(null, texts, null, null); }
    public static Reply of(byte[] data) { return new Reply(null, null, data, null); }
    public static Reply values(Object[] values) { return new Reply(null, null, null, values); }
    public static Reply when(boolean ok) { return ok ? of() : failed("failed"); }
  }

  /** Whether a request reads (1) or changes (2) files, or neither (0). */
  public static int files(String op) {
    return switch (op) {
      case "ListFiles", "ReadBytes", "ReadLines", "SyncFile" -> 1;
      case "AppendFile", "DeleteFile", "WriteBytes", "AppendBytes", "MoveFile" -> 2;
      default -> 0;
    };
  }

  /** Whether a request can wait for another thread of the program, so that it must not hold a lock. */
  public static boolean waits(String op) {
    return switch (op) {
      case "Connect", "Listen", "Accept", "Receive", "Send", "SendSome", "Ready", "Close", "StartTls", "ServeTls", "Dial", "Dialed", "Run", "CallC" -> true;
      default -> false;
    };
  }

  // Integers arrive as text. One that does not fit has the same effect as the largest or the smallest.
  private static long number(Object arg) {
    BigInteger n = new BigInteger((String) arg);
    return n.bitLength() < 64 ? n.longValue() : n.signum() < 0 ? Long.MIN_VALUE : Long.MAX_VALUE;
  }
  private static Path path(Object arg) throws IOException {
    if (((String) arg).isEmpty()) throw new IOException("empty path");
    return Path.of((String) arg);
  }
  private static Path newFile(Object arg) throws IOException {
    Path path = path(arg), parent = path.toAbsolutePath().getParent();
    if (parent != null) Files.createDirectories(parent);
    return path;
  }

  /** The answer to `ReadLines` from the bytes that follow `start`. */
  public static Reply lines(InputStream in, long start, long count) throws IOException {
    var input = new BufferedInputStream(in, 65536);
    var line = new ByteArrayOutputStream();
    var texts = new ArrayList<String>();
    texts.add("");
    long at = start;
    // A line longer than `count` is not cut.
    while (line.size() > 0 || at - start < count) {
      int b = input.read();
      if (b == 0) return Reply.failed("failed");
      if (b >= 0) at++;
      if (b >= 0 && b != '\n') { line.write(b); continue; }
      if (b < 0 && line.size() == 0) break;
      byte[] bytes = line.toByteArray();
      int n = bytes.length;
      if (b >= 0 && n > 0 && bytes[n - 1] == '\r') n--;
      // Unlike the constructor of String, a new decoder refuses what is not UTF-8.
      texts.add(StandardCharsets.UTF_8.newDecoder().decode(ByteBuffer.wrap(bytes, 0, n)).toString());
      line.reset();
      if (b < 0) break;
    }
    texts.set(0, Long.toString(at));
    return Reply.of(texts.toArray(new String[0]));
  }

  /** The caller reads standard input itself. An argument is a {@code String} or a {@code byte[]}. A list of numbers has commas
   *  and a list of texts is a {@code String[]}.
   *  The values for a C function are an {@code Object[]} with the elements of a {@link Reply}. */
  public static Reply request(String op, Object... args) {
    try {
      switch (op) {
        case "PrintError": {
          System.out.flush();
          new PrintStream(System.err, true, StandardCharsets.UTF_8).println(args[0]);
          return Reply.of();
        }
        case "SetExitCode": {
          long code = number(args[0]);
          if (code < 0 || code > 255) return Reply.failed("failed");
          exitCode = (int) code;
          return Reply.of();
        }
        case "GetEnv": {
          String value = System.getenv((String) args[0]);
          return value == null ? Reply.failed("failed") : Reply.of(value);
        }
        case "Now":
          return Reply.of(Long.toString(System.currentTimeMillis()));
        case "AppendFile":
          Files.writeString(newFile(args[0]), (String) args[1], StandardOpenOption.CREATE, StandardOpenOption.APPEND);
          return Reply.of();
        case "DeleteFile":
          Files.delete(path(args[0]));
          return Reply.of();
        case "ListFiles": {
          ArrayList<byte[]> names = new ArrayList<>();
          try (DirectoryStream<Path> entries = Files.newDirectoryStream(path(args[0]))) {
            for (Path p : entries) names.add(p.getFileName().toString().getBytes(StandardCharsets.UTF_8));
          }
          // The order of the UTF-8 bytes, as in native programs.
          Collections.sort(names, java.util.Arrays::compareUnsigned);
          return Reply.of(names.stream().map(b -> new String(b, StandardCharsets.UTF_8)).toArray(String[]::new));
        }
        case "ReadBytes": {
          Path file = path(args[0]);
          return Files.isRegularFile(file) ? Reply.of(Files.readAllBytes(file)) : Reply.failed("failed");
        }
        case "ReadLines": {
          Path file = path(args[0]);
          long start = number(args[1]), count = number(args[2]);
          if (start < 0 || count < 1) return Reply.failed("invalid");
          if (!Files.isRegularFile(file)) return Reply.failed("failed");
          try (var channel = Files.newByteChannel(file)) {
            return lines(Channels.newInputStream(channel.position(start)), start, count);
          }
        }
        case "WriteBytes":
          Files.write(newFile(args[0]), (byte[]) args[1]);
          return Reply.of();
        case "AppendBytes":
          Files.write(newFile(args[0]), (byte[]) args[1], StandardOpenOption.CREATE, StandardOpenOption.APPEND);
          return Reply.of();
        case "MoveFile": {
          Path from = path(args[0]);
          if (!Files.isRegularFile(from)) return Reply.failed("failed");
          Files.move(from, path(args[1]), StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING);
          return Reply.of();
        }
        case "SyncFile": {
          Path file = path(args[0]);
          if (!Files.isRegularFile(file)) return Reply.failed("failed");
          try (var channel = FileChannel.open(file, StandardOpenOption.WRITE)) { channel.force(true); }
          // The directory has the name of the file. Windows cannot open one and does not need it.
          if (File.separatorChar == '/') {
            try (var channel = FileChannel.open(file.toAbsolutePath().getParent())) { channel.force(true); }
          }
          return Reply.of();
        }
        case "RandomBytes": {
          long count = number(args[0]);
          if (count < 0 || count > 65536) return Reply.failed("invalid");
          byte[] bytes = new byte[(int) count];
          new SecureRandom().nextBytes(bytes);
          return Reply.of(bytes);
        }
        case "Connect":
          return Reply.of(Sockets.connect((String) args[0], number(args[1]), number(args[2])));
        case "Listen":
          return Reply.of(Sockets.listen((String) args[0], number(args[1])));
        case "Accept":
          return Reply.of(Sockets.accept(number(args[0]), number(args[1])));
        case "Receive":
          return Reply.of(Sockets.receive(number(args[0]), number(args[1]), number(args[2])));
        case "Send":
          Sockets.send(number(args[0]), (byte[]) args[1], number(args[2]));
          return Reply.of();
        case "SendSome":
          return Reply.of(Integer.toString(Sockets.sendSome(number(args[0]), (byte[]) args[1])));
        case "Ready":
          return Reply.of(Sockets.ready((String) args[0], (String) args[1], number(args[2])));
        case "Run":
          return Programs.run((String) args[0], (String[]) args[1], (byte[]) args[2], (String[]) args[3], (String) args[4], number(args[5]));
        case "CallC":
          return ForeignCalls.call((String) args[0], (Object[]) args[1]);
        case "Close":
          Sockets.close(number(args[0]));
          return Reply.of();
        case "StartTls":
          Sockets.startTls(number(args[0]), (String) args[1], (String) args[2], number(args[3]));
          return Reply.of();
        case "ServeTls":
          Sockets.serveTls(number(args[0]), (String) args[1], (String) args[2]);
          return Reply.of();
        case "Dial":
          return Reply.of(Sockets.dial((String) args[0], number(args[1]), args[2].equals("true"), (String) args[3], number(args[4])));
        case "Dialed":
          return Reply.of(Sockets.dialed(number(args[0])));
        default:
          return Reply.failed("unavailable");
      }
    } catch (Sockets.Failure e) {
      return Reply.failed(e.reason);
    } catch (IOException e) {
      return Reply.failed(waits(op) ? Sockets.reason(e) : "failed");
    } catch (Exception e) {
      return Reply.failed("failed");
    }
  }
}
