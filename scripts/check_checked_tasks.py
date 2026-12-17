"""Run from the project root after compiling CheckedCopies (see CHECKED_TASKS.md)."""
import os
from pathlib import Path
import subprocess
import tempfile


def check(mode, command):
    keys = [f"out-{i:03d}.txt" for i in range(65)]
    content = "hello あ😀".encode()
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        source = directory / "input.txt"
        source.write_bytes(content)

        # The only conflict spans the first and last waves of the schedule.
        failed = subprocess.run(command + keys + keys[:1], cwd=work, capture_output=True, timeout=60)
        assert failed.returncode == 1 and b"conflict:copy:out-000.txt" in failed.stderr, failed
        assert not failed.stdout and list(directory.iterdir()) == [source], failed
        assert source.read_bytes() == content

        ok = subprocess.run(command + keys, cwd=work, capture_output=True, timeout=60, check=True)
        assert ok.stdout.decode().splitlines() == keys, ok.stdout
        assert all((directory / key).read_bytes() == content for key in keys)
        assert len(list(directory.iterdir())) == 1 + len(keys)
        print(f"{mode} passed (66 rejected before publication, 65 copies with ordered results)")


if __name__ == "__main__":
    root = Path.cwd()
    windows = os.name == "nt"
    cli = root / "bin" / ("tautic.cmd" if windows else "tautic")
    native = root / "target" / ("stage18.exe" if windows else "stage18")
    example = root / "examples" / "CheckedCopies.taut"
    check("native", [str(native)])
    check("jvm", ["java", "-jar", str(root / "target" / "stage18.jar")])
    check("interpreter", [str(cli), "run", str(example), "--strict", "--"])
