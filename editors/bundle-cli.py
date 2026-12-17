"""Stage the CLI runtime in a clean directory before VSIX packaging."""
from pathlib import Path
import sys
import zipfile

dest = Path(__file__).resolve().parent / "vscode/dist/runtime"
with zipfile.ZipFile(sys.argv[1]) as archive:
    files = {}
    for name in archive.namelist():
        root, _, relative = name.partition("/")
        if relative.startswith(("lib/", "stdlib/", "notices/")):
            file = dest / relative
            if not file.resolve().is_relative_to(dest.resolve()):
                raise ValueError(name)
            files[file] = name
    if not all(any(file.relative_to(dest).as_posix().startswith(prefix) for file in files)
               for prefix in ("lib/tautic_", "stdlib/", "notices/")):
        raise ValueError("Missing CLI files")
    if dest.is_symlink():
        raise ValueError(dest)
    for previous in dest.rglob("*"):
        if previous.is_file() and previous not in files:
            previous.unlink()
    for file, name in files.items():
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(archive.read(name))
