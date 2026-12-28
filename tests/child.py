"""A program for the test of `runCommand`, the same on every system."""
import os, sys, time

out = sys.stdout.buffer
match sys.argv[1]:
    case "show":
        text = "".join(f"<{a}>" for a in sys.argv[2:]) + f" {os.environ.get('TAUTIC_CHILD')} {os.path.basename(os.getcwd())}"
        out.write(text.encode())
    case "copy":
        while data := sys.stdin.buffer.read1(65536):
            out.write(data)
            out.flush()
    case "both":
        for _ in range(40000):
            out.write(b"0123456789")
            sys.stderr.buffer.write(b"abcde")
            out.flush()
            sys.stderr.buffer.flush()
    case "fail":
        sys.stderr.write("no luck")
        sys.exit(7)
    case "bytes":
        out.write(bytes([0, 255, 10]))
    case "sleep":
        out.write(b"early")
        out.flush()
        time.sleep(60)
