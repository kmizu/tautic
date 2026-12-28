"""Put the compiler of one platform into a clean directory before VSIX packaging: PACKAGE."""
from pathlib import Path
import shutil
import sys
import tarfile
import zipfile

dest = Path(__file__).resolve().parent / "vscode/dist/runtime"
package = sys.argv[1]
if package.endswith(".zip"):
    with zipfile.ZipFile(package) as archive:
        files = {name: archive.read(name) for name in archive.namelist()}
else:
    with tarfile.open(package) as archive:
        files = {entry.name: archive.extractfile(entry).read() for entry in archive if entry.isfile()}
files = {name.partition("/")[2]: data for name, data in files.items()}
files = {name: data for name, data in files.items() if name == "stdlib.image" or name.startswith(("bin/", "stdlib/", "notices/"))}
if not all(any(name.startswith(prefix) for name in files) for prefix in ("bin/tautic", "stdlib.image", "stdlib/", "notices/")):
    raise ValueError("Missing CLI files")
if dest.is_symlink():
    raise ValueError(dest)
shutil.rmtree(dest, ignore_errors=True)
for name, data in files.items():
    file = dest / name
    if not file.resolve().is_relative_to(dest):
        raise ValueError(name)
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_bytes(data)
    file.chmod(0o755 if name.startswith("bin/") else 0o644)
