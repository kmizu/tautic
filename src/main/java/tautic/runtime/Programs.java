package tautic.runtime;

import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.concurrent.TimeUnit;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/** Runs other programs for {@code tautic run} and compiled JARs. process.c does the same for native programs. */
final class Programs {
  private static final boolean WINDOWS = System.getProperty("os.name", "").toLowerCase(Locale.ROOT).contains("win");

  private Programs() {}

  private static final class Failure extends Exception {
    final String reason;
    Failure(String reason) {
      super(reason, null, false, false);
      this.reason = reason;
    }
  }

  /** The program for a name. Without a folder in the name, only PATH counts, not the current folder. */
  private static String find(String name) throws Failure {
    if (name.indexOf('/') >= 0 || WINDOWS && (name.indexOf('\\') >= 0 || name.indexOf(':') >= 0)) {
      return !WINDOWS || new File(name).isFile() ? name : name + ".exe";
    }
    String path = System.getenv("PATH");
    String reason = "not found";
    for (String folder : (path == null ? "/usr/bin:/bin" : path).split(File.pathSeparator)) {
      if (folder.isEmpty()) continue;
      File file = new File(folder, name);
      if (WINDOWS && !file.isFile()) file = new File(folder, name + ".exe");
      if (!file.isFile()) continue;
      if (file.canExecute()) return file.getPath();
      reason = "denied";
    }
    throw new Failure(reason);
  }

  /** An argument so that a Windows program reads it back unchanged. Java adds quotation marks only for spaces,
   * and leaves an argument alone that already has them around it. */
  static String quoted(String s) {
    if (!s.isEmpty() && s.chars().noneMatch(c -> c == '"' || Character.isWhitespace(c) || Character.isSpaceChar(c))) return s;
    StringBuilder to = new StringBuilder("\"");
    int slashes = 0;
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      // Backslashes are special only before a quotation mark.
      if (c == '"') to.repeat('\\', slashes + 1);
      slashes = c == '\\' ? slashes + 1 : 0;
      to.append(c);
    }
    return to.repeat('\\', slashes).append('"').toString();
  }

  /** The arguments for {@link ProcessBuilder}. */
  private static List<String> arguments(String[] args) throws Failure {
    if (!WINDOWS) return List.of(args);
    // With this setting, Java escapes everything except arguments that have quotation marks around them.
    boolean strict = "false".equalsIgnoreCase(System.getProperty("jdk.lang.Process.allowAmbiguousCommands"));
    List<String> all = new ArrayList<>();
    for (String arg : args) {
      if (strict && arg.length() > 1 && arg.startsWith("\"") && arg.endsWith("\"")) throw new Failure("invalid");
      all.add(strict ? arg : quoted(arg));
    }
    return all;
  }

  private static final Pattern CODE = Pattern.compile("error[=:] ?(\\d+)");

  /** Java gives the code of the system only in the text, after the name of the program. */
  private static String reason(IOException e) {
    String code = "";
    for (Matcher m = CODE.matcher(String.valueOf(e.getMessage())); m.find();) code = m.group(1);
    return switch (code) {
      case "2", "3", "20" -> "not found";
      case "1", "5", "13" -> "denied";
      default -> "failed";
    };
  }

  /** Reads everything on another thread. */
  private static final class Reader extends Thread {
    private final InputStream from;
    byte[] bytes = {};
    Reader(InputStream from) {
      this.from = from;
      setDaemon(true);
      start();
    }
    @Override public void run() {
      try {
        bytes = from.readAllBytes();
      } catch (IOException closed) {
        // The program was stopped.
      }
    }
  }

  static HostOps.Reply run(String program, String[] args, byte[] input, String[] env, String directory, long timeout) {
    try {
      return HostOps.Reply.values(execute(program, args, input, env, directory, timeout));
    } catch (Failure e) {
      return HostOps.Reply.failed(e.reason);
    }
  }

  private static Object[] execute(String program, String[] args, byte[] input, String[] env, String directory, long timeout) throws Failure {
    List<String> command = new ArrayList<>(List.of(args));
    command.add(0, program);
    for (String text : command) if (text.indexOf('\0') >= 0) throw new Failure("invalid");
    if (program.isEmpty() || directory.indexOf('\0') >= 0) throw new Failure("invalid");
    for (String variable : env) if (variable.indexOf('=') < 1 || variable.indexOf('\0') >= 0) throw new Failure("invalid");
    if (!directory.isEmpty() && !Files.isDirectory(Path.of(directory))) throw new Failure("no directory");
    String file = find(program);
    // cmd.exe reads the arguments of a script again, with rules of its own that let them run commands.
    String name = file.toLowerCase(Locale.ROOT).replaceAll("[ .]+$", "");
    if (WINDOWS && (name.endsWith(".bat") || name.endsWith(".cmd"))) throw new Failure(new File(file).isFile() ? "invalid" : "not found");
    command = new ArrayList<>(arguments(args));
    command.add(0, file);

    ProcessBuilder builder = new ProcessBuilder(command);
    if (!directory.isEmpty()) builder.directory(new File(directory));
    for (String variable : env) {
      int end = variable.indexOf('=');
      builder.environment().put(variable.substring(0, end), variable.substring(end + 1));
    }
    boolean limited = timeout > 0 && timeout < 1L << 50;
    long until = System.nanoTime() + (limited ? TimeUnit.MILLISECONDS.toNanos(Math.min(timeout, 1L << 40)) : 0);
    System.out.flush();
    Process process;
    try {
      process = builder.start();
    } catch (IOException e) {
      throw new Failure(reason(e));
    }
    Reader output = new Reader(process.getInputStream()), errors = new Reader(process.getErrorStream());
    Thread writer = new Thread(() -> {
      try (OutputStream to = process.getOutputStream()) {
        to.write(input);
      } catch (IOException e) {
        // A program may end without reading its input.
      }
    });
    writer.setDaemon(true);
    writer.start();
    try {
      for (Reader reader : List.of(output, errors)) {
        if (!limited) reader.join();
        else {
          TimeUnit.NANOSECONDS.timedJoin(reader, until - System.nanoTime());
          if (reader.isAlive()) throw new Failure("timeout");
        }
      }
      if (!limited) process.waitFor();
      else if (!process.waitFor(until - System.nanoTime(), TimeUnit.NANOSECONDS)) throw new Failure("timeout");
      return new Object[] { BigInteger.valueOf(process.exitValue()), output.bytes, errors.bytes };
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      throw new Failure("failed");
    } finally {
      process.destroyForcibly();
    }
  }
}
