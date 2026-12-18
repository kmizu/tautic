"""Exercise the installed VSIX in a clean VS Code instance with no external Tautic."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

editor, vsix = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
tests = Path(__file__).resolve().parents[1] / "editors/vscode/integration.js"
cli = editor.parent / "bin" / ("code.cmd" if os.name == "nt" else "code")
with tempfile.TemporaryDirectory(prefix="tautic-vsix-", ignore_cleanup_errors=True) as folder:
    base = Path(folder).resolve()
    work = base / "work"
    work.mkdir()
    # VS Code requires a development extension for the test entry point.
    # Keep this empty host separate from the installed product under test.
    host = base / "host"
    host.mkdir()
    (host / "package.json").write_text(json.dumps({
        "name": "test-host", "publisher": "local", "version": "0.0.1",
        "engines": {"vscode": "^1.85.0"}
    }))
    env = dict(os.environ, TAUTIC_VSIX_TEST=str(base))
    env.pop("TAUTIC_STDLIB", None)
    env["PATH"] = os.pathsep.join(
        d for d in os.get_exec_path() if Path(d).is_absolute()
        and not any((Path(d) / name).is_file() for name in ("tautic", "tautic.exe", "tautic.cmd"))
    )
    flags = [f"--user-data-dir={base / 'profile'}", f"--extensions-dir={base / 'extensions'}"]
    subprocess.run([cli, *flags, "--install-extension", vsix], env=env, check=True, timeout=90)
    installed, = (base / "extensions").glob("kmizu.tautic-*")
    report = base / "vscode-smoke.txt"
    for mode, development in enumerate((host, installed)):
        report.unlink(missing_ok=True)
        env["TAUTIC_TEST_MODE"] = "1" if mode else ""
        workspace = work / f"project-{mode}"
        workspace.mkdir()
        result = subprocess.run([editor, f"--user-data-dir={base / f'profile-{mode}'}", flags[1],
                                 "--disable-updates", "--disable-workspace-trust",
                                 f"--extensionDevelopmentPath={development}", f"--extensionTestsPath={tests}",
                                 workspace], env=env, timeout=180)
        if not report.exists():
            sys.exit(f"VS Code exited without a test report (exit {result.returncode})")
        message = report.read_text(encoding="utf-8")
        print(message)
        result.check_returncode()
        if not message.startswith("PASS "):
            sys.exit(1)
