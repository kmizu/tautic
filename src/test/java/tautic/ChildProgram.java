package tautic;

import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;

/** A program for the tests of `runCommand`, the same on every system. */
public final class ChildProgram {
  private ChildProgram() {}

  public static void main(String[] args) throws Exception {
    PrintStream out = new PrintStream(System.out, false, StandardCharsets.UTF_8);
    switch (args[0]) {
      case "show":
        for (int i = 1; i < args.length; i++) out.print("<" + args[i] + ">");
        out.print(" " + System.getenv("TAUTIC_CHILD") + " " + Path.of("").toAbsolutePath().getFileName());
        break;
      case "copy":
        System.in.transferTo(out);
        break;
      case "both":
        for (int i = 0; i < 40000; i++) {
          out.print("0123456789");
          System.err.print("abcde");
        }
        break;
      case "fail":
        System.err.print("no luck");
        System.err.flush();
        System.exit(7);
        break;
      case "bytes":
        out.write(new byte[] { 0, (byte) 255, 10 });
        break;
      case "sleep":
        out.print("early");
        out.flush();
        Thread.sleep(60000);
        break;
      default:
        break;
    }
    out.flush();
  }
}
