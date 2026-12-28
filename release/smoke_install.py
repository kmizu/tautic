"""Run the one-command installer against dist/, as on a new machine.

Serves dist/ with the layout of GitHub releases. On GitHub Actions for Windows it
also checks the user PATH in the registry, so do not set GITHUB_ACTIONS locally.
"""

import functools
import http.server
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time

version = os.environ["VERSION"]
windows = os.name == "nt"
repo = Path(__file__).resolve().parent.parent
started = time.monotonic()
sys.stdout.reconfigure(encoding="utf8", errors="replace")


def ask(port, data, size):
    """Send a request as soon as the server listens and read a reply of the given size."""
    limit = time.monotonic() + 60
    while True:
        try:
            with socket.create_connection(("127.0.0.1", port), timeout=10) as client:
                client.sendall(data)
                reply = b""
                while len(reply) < size and (part := client.recv(size - len(reply))):
                    reply += part
                return reply
        except ConnectionRefusedError:
            if time.monotonic() > limit:
                raise
            time.sleep(0.2)


def stop(process):
    # The launcher for Windows is a batch file, so Tautic is a child of the process.
    if windows:
        subprocess.run(["taskkill", "/F", "/T", "/PID", str(process.pid)], check=True)
    else:
        process.kill()
    process.wait()


# A space and non-ASCII letters, as in many real user names. Batch files on Windows only
# have the letters of the system code page, which is Western European on GitHub's machines.
user = "Zoë" if windows else "太郎"
with tempfile.TemporaryDirectory(prefix=f"Tautic {user} ", ignore_cleanup_errors=True) as tmp:
    tmp = Path(tmp)
    web = tmp / "web"
    for folder in ("latest/download", f"download/v{version}"):
        (web / folder).mkdir(parents=True)
        for file in Path("dist").iterdir():
            shutil.copy(file, web / folder)
    handler = functools.partial(http.server.SimpleHTTPRequestHandler, directory=str(web))
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()

    home = tmp / "home"
    home.mkdir()
    env = {k: v for k, v in os.environ.items() if not k.startswith("TAUTIC")}
    env["TAUTIC_RELEASES"] = f"http://127.0.0.1:{server.server_port}"
    env["no_proxy"] = env["NO_PROXY"] = "127.0.0.1"
    if windows:
        root = home / ".tautic"
        env["TAUTIC_HOME"] = str(root)
        system = Path(os.environ["SystemRoot"], "System32")
        path = [str(system), str(system / "WindowsPowerShell/v1.0")]
        shell = shutil.which(os.environ.get("TAUTIC_TEST_SHELL", "powershell"))
        # The documented command evaluates the text in the current session.
        script = str(repo / "docs/install.ps1").replace("'", "''")
        install = [shell, "-NoProfile", "-Command",
                   f"Get-Content -Raw -Encoding UTF8 '{script}' | Invoke-Expression"]
        if "GITHUB_ACTIONS" not in os.environ:
            env["TAUTIC_NO_MODIFY_PATH"] = "1"
        cli = root / "bin/tautic.cmd"
    else:
        root = home / ".tautic"
        env["HOME"] = str(home)
        env["SHELL"] = "/bin/bash"
        env.pop("ZDOTDIR", None)
        path = ["/usr/bin", "/bin", "/usr/sbin", "/sbin"]
        install = ["/bin/sh", str(repo / "docs/install.sh")]
        cli = root / "bin/tautic"
    env["PATH"] = os.pathsep.join(path)

    def run(*args, cwd=tmp, fails=False, env=env):
        result = subprocess.run([str(a) for a in args], cwd=cwd, env=env, encoding="utf8",
                                errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, flush=True)
        if (result.returncode != 0) != fails:
            raise RuntimeError(f"exit code {result.returncode}: {args}")
        return result.stdout.strip()

    # A damaged download must not leave a launcher behind.
    archives = [f for f in (web / f"download/v{version}").iterdir()
                if f.name.startswith(f"tautic-{version}-")]
    for archive in archives:
        archive.rename(archive.with_suffix(".good"))
        archive.write_bytes(b"damaged")
    if "hecksum mismatch" not in run(*install, fails=True):
        raise RuntimeError("damaged archive not reported")
    if cli.exists() or list(root.glob("versions/*")):
        raise RuntimeError("damaged archive installed")
    for archive in archives:
        archive.with_suffix(".good").replace(archive)

    # An older version is replaced and a second run repairs the installation.
    (root / "versions/0.0.1/bin").mkdir(parents=True)
    run(*install)
    run(*install)
    if [p.name for p in (root / "versions").iterdir()] != [version]:
        raise RuntimeError(sorted((root / "versions").iterdir()))
    if windows and "GITHUB_ACTIONS" in os.environ:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, "Environment") as key:
            value, kind = winreg.QueryValueEx(key, "Path")
        if value.split(";").count(str(root / "bin")) != 1 or kind != winreg.REG_EXPAND_SZ:
            raise RuntimeError((value, kind))
    if not windows:
        name = ".bash_profile" if sys.platform == "darwin" else ".bashrc"
        if (home / name).read_text(encoding="utf8").count(f'{root}/bin:$PATH"') != 1:
            raise RuntimeError("PATH not added exactly once")
        found = run("/bin/bash", "-c", f'. "$HOME/{name}"; command -v tautic')
        if found != str(cli):
            raise RuntimeError(found)

    health = json.loads(run(cli, "doctor", "--json"))
    library = next(c for c in health["checks"] if c["name"] == "stdlib")
    installed = root / "versions" / version / "stdlib/Prelude.taut"
    if not health["ok"] or health["version"] != version or not installed.samefile(library["detail"]):
        raise RuntimeError(health)
    run(cli, "init", "hello")
    app = tmp / "hello"
    if run(cli, "run", cwd=app) != "Total: 5000":
        raise RuntimeError("unexpected output")
    run(cli, "test", cwd=app)
    # PATH has a compiler on some machines, so check which one is used.
    run(cli, "toolchain", "install")
    health = json.loads(run(cli, "doctor", "--native", "--json"))
    native = next(c for c in health["checks"] if c["name"] == "native")
    if not native["detail"].startswith(str(root / "toolchain")):
        raise RuntimeError(native)
    run(cli, "compile", cwd=app)
    if run(app / ("dist/Main.exe" if windows else "dist/Main"), "Alice") != "Alice: 5000":
        raise RuntimeError("unexpected output of the native program")
    # An example that readers of the documentation try first: a server that Redis clients can use.
    example = root / "versions" / version / "examples/key-value-server"
    server_exe = tmp / ("kv.exe" if windows else "kv")
    run(cli, "compile", example, "-o", tmp / "kv")
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        port = probe.getsockname()[1]
    for command in ([server_exe], [cli, "run", example, "--"]):
        process = subprocess.Popen([str(a) for a in command] + ["values.log", str(port)], cwd=tmp, env=env)
        try:
            for request, reply in (("SET name Alice", b"+OK\r\n"), ("GET name", b"$5\r\nAlice\r\n")):
                words = request.split()
                data = f"*{len(words)}\r\n" + "".join(f"${len(w)}\r\n{w}\r\n" for w in words)
                answer = ask(port, data.encode(), len(reply))
                if answer != reply:
                    raise RuntimeError(f"{request}: {answer}")
        finally:
            stop(process)
    if not windows:
        run(*install, "--uninstall")
        if os.path.lexists(cli) or (root / "versions").exists() or (root / "toolchain").exists():
            raise RuntimeError("files left after uninstalling")
    server.shutdown()
print(f"Installer check passed in {time.monotonic() - started:.0f} s")
