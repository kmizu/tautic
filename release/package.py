"""Package the compiler for the platform that this runs on.

Run from the repo root after

    cargo build --release --locked --manifest-path rust/Cargo.toml --bin tautic --bin tautic-elab

with TAUTIC_VERSION set to VERSION.
"""

import io
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tarfile
import tempfile
import zipfile

SYSTEMS = {"Linux": "linux", "Darwin": "macos", "Windows": "windows"}
MACHINES = {"x86_64": "x64", "amd64": "x64", "aarch64": "arm64", "arm64": "arm64"}

version = os.environ["VERSION"]
target = f"{SYSTEMS[platform.system()]}-{MACHINES[platform.machine().lower()]}"
windows = target.startswith("windows")
exe = ".exe" if windows else ""
built = Path("rust/target/release")
program = f"bin/tautic{exe}"

files = {program: (built / f"tautic{exe}").read_bytes()}
answer = subprocess.check_output([built / f"tautic{exe}", "version"], text=True).strip()
if answer != f"tautic {version}":
    raise ValueError(f"unexpected version: {answer}")
for name in subprocess.check_output(["git", "ls-files", "examples", "stdlib"], text=True).splitlines():
    files[name] = Path(name).read_bytes()

# The library with its proofs checked, so that programs that import it start at once.
with tempfile.TemporaryDirectory() as tmp:
    library = Path(tmp) / "stdlib"
    library.mkdir()
    # The same bytes as in the package, also where Git has changed the ends of lines.
    for name, data in files.items():
        if re.fullmatch(r"stdlib/[^/]+\.taut", name):
            (library / Path(name).name).write_bytes(data)
    image = Path(tmp) / "stdlib.image"
    subprocess.run([built / f"tautic-elab{exe}", "--pack", library, image], check=True)
    files["stdlib.image"] = image.read_bytes()

# The licenses of the crates in the program ask for a copy.
manifest = ["--manifest-path", "rust/Cargo.toml", "--locked"]
tree = subprocess.check_output(
    ["cargo", "tree", *manifest, "-p", "tautic-cli", "-e", "normal", "--prefix", "none", "-f", "{p}"], text=True
)
used = {tuple(line.split()[:2]) for line in tree.splitlines() if line.strip()}
metadata = json.loads(subprocess.check_output(["cargo", "metadata", *manifest, "--format-version", "1"]))
for package in metadata["packages"]:
    if package["source"] is None or (package["name"], "v" + package["version"]) not in used:
        continue
    folder = Path(package["manifest_path"]).parent
    texts = [p for p in sorted(folder.iterdir()) if re.match(r"(LICEN[CS]E|COPYING|NOTICE|UNLICENSE)", p.name, re.I) and p.is_file()]
    if not texts:
        raise ValueError(f"{package['name']} has no license text")
    parts = [f"{package['name']} {package['version']}: {package['license']}\n"]
    parts += [f"\n{p.name}\n\n{p.read_text(encoding='utf8')}" for p in texts]
    files[f"notices/{package['name']}.txt"] = "".join(parts).encode()
rust = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
files["notices/rust-library.html"] = Path(rust, "share/doc/rust/COPYRIGHT-library.html").read_bytes()

files["LICENSE"] = Path("LICENSE").read_bytes()
readme = Path("release/README.txt").read_text(encoding="utf8")
files["README.txt"] = readme.replace("@version@", version).encode()

base = f"tautic-{version}/"
Path("dist").mkdir(exist_ok=True)
if windows:
    out = Path(f"dist/tautic-{version}-{target}.zip")
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as archive:
        for name, data in sorted(files.items()):
            archive.writestr(base + name, data)
else:
    out = Path(f"dist/tautic-{version}-{target}.tar.gz")
    with tarfile.open(out, "w:gz") as archive:
        for name, data in sorted(files.items()):
            entry = tarfile.TarInfo(base + name)
            entry.mode = 0o755 if name == program else 0o644
            entry.size = len(data)
            archive.addfile(entry, io.BytesIO(data))
print(out, f"{out.stat().st_size / 1e6:.1f} MB")
