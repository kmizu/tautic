"""Package the sbt-staged runtime and tracked Tautic sources from the repo root."""

from pathlib import Path
import io
import os
import subprocess
import tarfile
import zipfile

version = os.environ["VERSION"]
base = f"tautic-{version}/"
files = {}
for name in (
    subprocess.check_output(["git", "ls-files", "examples", "stdlib"])
    .decode()
    .splitlines()
):
    files[name] = Path(name).read_bytes()
for p in Path("target/cli-lib").glob("*.jar"):
    with zipfile.ZipFile(p) as jar:
        if jar.testzip():
            raise ValueError(p)
    files["lib/" + p.name] = p.read_bytes()
for p in Path("release/notices").glob("*.txt"):
    files["notices/" + p.name] = p.read_bytes()
files["LICENSE"] = Path("LICENSE").read_bytes()
files["README.txt"] = (
    Path("release/README.txt")
    .read_text(encoding="utf8")
    .replace("@version@", version)
    .encode()
)
# The cached classes of package_runtime.py need the same order on every system, which `lib/*` does not give.
jars = sorted(name for name in files if name.startswith("lib/"))
classpath = {
    "tautic": ":".join("$root/" + jar for jar in jars),
    "tautic.cmd": ";".join("%~dp0..\\" + jar.replace("/", "\\") for jar in jars),
}
for name in ("tautic", "tautic.cmd"):
    data = Path("release", name).read_text(encoding="utf8")
    data = data.replace("@classpath@", classpath[name])
    files["bin/" + name] = (
        data.replace("\n", "\r\n") if name.endswith(".cmd") else data
    ).encode()
out = Path(f"dist/tautic-cli-{version}.zip")
tar = Path(f"dist/tautic-cli-{version}.tar.gz")
out.parent.mkdir(exist_ok=True)
with (
    zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as z,
    tarfile.open(tar, "w:gz") as t,
):
    for name, data in sorted(files.items()):
        entry = tarfile.TarInfo(base + name)
        entry.mode = 0o755 if name == "bin/tautic" else 0o644
        entry.size = len(data)
        z.writestr(entry.name, data)
        t.addfile(entry, io.BytesIO(data))
