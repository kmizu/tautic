"""Prepare a local Zed development extension from this checkout."""
from pathlib import Path
import shutil
import subprocess

editors = Path(__file__).resolve().parent
target = editors.parent / "target"
grammar = target / "tree-sitter-tautic"
grammar.mkdir(parents=True, exist_ok=True)
source = editors / "tree-sitter-tautic"
for path in ("grammar.js", "src/parser.c", "src/tree_sitter/parser.h"):
    (grammar / path).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / path, grammar / path)

def git(*args):
    return subprocess.check_output(["git", *args], cwd=grammar, text=True).strip()

# Zed fetches grammars by revision. This local repository only contains the parser.
git("init", "-q")
git("add", "grammar.js", "src")
if git("diff", "--cached", "--name-only"):
    git("-c", "user.name=Tautic", "-c", "user.email=build@localhost",
        "commit", "--no-gpg-sign", "-qm", "Build Tautic grammar")
zed = editors / "zed"
manifest = (zed / "extension.toml.in").read_text(encoding="utf8")
manifest = manifest.replace("@repository@", grammar.as_uri()).replace("@revision@", git("rev-parse", "HEAD"))
(zed / "extension.toml").write_text(manifest, encoding="utf8")
print(zed)
