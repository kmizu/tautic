"""Linux probe for concurrent private writes and safe publication in OwnedFiles."""
from pathlib import Path
import subprocess
import sys
import tempfile


def instrument(code):
    # Both child files must be complete before either worker can publish.
    # Serializing all writes behind one lock would deadlock here.
    entry = "static int taut_publish(const char *tmp, const char *path, int shared) {"
    main = "int main(int argc, char** argv) {"
    assert code.count(entry) == code.count(main) == 1
    code = code.replace(entry, "static pthread_barrier_t ready;\n" + entry + """
  int result = pthread_barrier_wait(&ready);
  if (result && result != PTHREAD_BARRIER_SERIAL_THREAD) abort();
""")
    return code.replace(main, main + "\n  if (pthread_barrier_init(&ready, NULL, 2)) abort();")


def check(source):
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        src, exe = work / "demo.c", work / "demo"
        src.write_text(instrument(source.read_text()))
        subprocess.run(["gcc", "-O1", "-g", "-std=c11", "-pthread", "-no-pie",
                        "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                        str(src), "-o", str(exe)], check=True)
        for data in (b"", "shared-あ😀\n".encode() * 100000):
            (work / "input.txt").write_bytes(data)
            run = subprocess.run([exe], cwd=work, timeout=20, capture_output=True)
            assert (run.returncode, run.stdout, run.stderr) == (0, b"copied\n", b""), run
            for name in ("a.txt", "b.txt"):
                assert (work / name).read_bytes() == data
            assert not list(work.glob("*.tautic-*"))
            print("two writers rendezvoused before publication,", len(data), "bytes each")
        (work / "input.txt").unlink()
        run = subprocess.run([exe], cwd=work, timeout=20, capture_output=True)
        assert run.returncode == 1 and b"missing input" in run.stderr and not run.stdout, run
        for name in ("a.txt", "b.txt"):
            assert (work / name).read_bytes() == data
        print("missing input preserved both previous outputs")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
