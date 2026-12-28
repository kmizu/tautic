"""Install dist/ with Homebrew or Scoop, from a local copy of the release."""

import functools
import http.server
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading

from cached_classes import check_cached_classes

manager = sys.argv[1]
version = os.environ["VERSION"]


def run(*args, **options):
    # Scoop itself is a .cmd file, which Windows finds only through its full path.
    subprocess.run([shutil.which(args[0]), *args[1:]], check=True, **options)


with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
    files = Path(tmp) / f"download/v{version}"
    shutil.copytree("dist", files)
    handler = functools.partial(http.server.SimpleHTTPRequestHandler, directory=tmp)
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    # The digests stay those of the release. Only the location changes.
    name = "tautic.rb" if manager == "brew" else "tautic.json"
    manifest = Path(tmp) / name
    text = Path("dist", name).read_text(encoding="utf8")
    published = f"https://github.com/tautic-lang/tautic/releases/download/v{version}/"
    if published not in text:
        raise RuntimeError("release address not found in " + name)
    manifest.write_text(
        text.replace(published, f"http://127.0.0.1:{server.server_port}/download/v{version}/"),
        encoding="utf8",
    )
    if manager == "brew":
        os.environ["HOMEBREW_NO_AUTO_UPDATE"] = "1"
        os.environ["HOMEBREW_NO_INSTALL_CLEANUP"] = "1"
        run("brew", "tap-new", "--no-git", "tautic-lang/tautic")
        tap = subprocess.check_output(["brew", "--repository", "tautic-lang/tautic"], text=True)
        shutil.copy(manifest, Path(tap.strip()) / "Formula/tautic.rb")
        run("brew", "install", "tautic-lang/tautic/tautic")
        run("brew", "test", "tautic-lang/tautic/tautic")
    else:
        run("scoop", "install", str(manifest))
        run("tautic", "doctor")
        prefix = subprocess.check_output([shutil.which("scoop"), "prefix", "tautic"], text=True)
        check_cached_classes(prefix.strip())
        run("tautic", "init", "hello", cwd=tmp)
        run("tautic", "run", cwd=Path(tmp) / "hello")
    server.shutdown()
