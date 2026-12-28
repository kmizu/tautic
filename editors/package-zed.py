"""Build an installed-layout Zed extension for this checkout."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import zipfile

editors = Path(__file__).resolve().parent
target = editors.parent / "target"
zed = editors / "zed"
src = editors / "tree-sitter-tautic" / "src"
subprocess.run([sys.executable, editors / "prepare-zed.py"], check=True)
subprocess.run(["cargo", "build", "--locked", "--release", "--target", "wasm32-wasip2",
                "--target-dir", zed / "target"], cwd=zed, check=True)
zig = shutil.which("zig") or target / "tools/ziglang/zig.exe"
sysroot = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
host = next(line.split()[1] for line in subprocess.check_output(
    ["rustc", "-vV"], text=True).splitlines() if line.startswith("host:"))
lld = sysroot / "lib/rustlib" / host / "bin" / ("rust-lld.exe" if sys.platform == "win32" else "rust-lld")
obj = target / "tautic-parser.o"
wasm = target / "tautic.wasm"
subprocess.run([zig, "cc", "-target", "wasm32-wasi", "-Os", "-fPIC", "-c",
                "-I", src, src / "parser.c", "-o", obj], check=True)
subprocess.run([lld, "-flavor", "wasm", "-shared", "--no-entry", "--export=tree_sitter_tautic",
                "--allow-undefined", obj, "-o", wasm], check=True)
archive = target / "tautic-zed.zip"
with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED) as out:
    out.write(zed / "LICENSE", "tautic/LICENSE")
    out.write(zed / "target/wasm32-wasip2/release/tautic_zed.wasm", "tautic/extension.wasm")
    out.write(wasm, "tautic/grammars/tautic.wasm")
    manifest = (zed / "extension.toml.in").read_text(encoding="utf8")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=editors, text=True).strip()
    manifest = manifest.replace("@repository@", "https://github.com/tautic-lang/tautic")
    manifest = manifest.replace("@revision@", revision).replace(
        "[grammars.tautic]", '[grammars.tautic]\npath = "editors/tree-sitter-tautic"')
    out.writestr("tautic/extension.toml", manifest)
    for file in sorted((zed / "languages/tautic").iterdir()):
        if file.is_file():
            data = file.read_bytes()
            if file.name == "tasks.json":
                data = data.replace(b"runtime-0.1.12", b"runtime-" + os.getenv("TAUTIC_CLI_VERSION", "0.1.12").encode())
            out.writestr("tautic/languages/tautic/" + file.name, data)
print(archive)
