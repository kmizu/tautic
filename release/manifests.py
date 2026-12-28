"""Write SHA256SUMS, the Homebrew formula and the Scoop manifest into dist/."""

import hashlib
import json
import os
from pathlib import Path

REPO = "https://github.com/tautic-lang/tautic"
version = os.environ["VERSION"]
dist = Path("dist")
sums = {
    path.name: hashlib.sha256(path.read_bytes()).hexdigest()
    for path in sorted(dist.glob("tautic-*"))
}
windows = f"tautic-{version}-windows-x64.zip"
unix = {
    target: f"tautic-{version}-{target}.tar.gz"
    for target in ("linux-x64", "linux-arm64", "macos-x64", "macos-arm64")
}
expected = [windows, *unix.values()]
if missing := [name for name in expected if name not in sums]:
    raise SystemExit(f"missing packages: {missing}")
description = "Programming language and proof assistant with a small trusted kernel"


def package(target):
    return f'''url "{REPO}/releases/download/v{version}/{unix[target]}"
      sha256 "{sums[unix[target]]}"'''


(dist / "tautic.rb").write_text(
    f'''class Tautic < Formula
  desc "{description}"
  homepage "{REPO}"
  version "{version}"
  license "MIT"

  on_macos do
    on_arm do
      {package("macos-arm64")}
    end
    on_intel do
      {package("macos-x64")}
    end
  end

  on_linux do
    on_arm do
      {package("linux-arm64")}
    end
    on_intel do
      {package("linux-x64")}
    end
  end

  def install
    libexec.install Dir["*"]
    bin.install_symlink libexec/"bin/tautic"
  end

  test do
    system bin/"tautic", "doctor"
    system bin/"tautic", "init", "hello"
    assert_match "Total: 5000", shell_output("#{{bin}}/tautic run hello")
  end
end
''',
    encoding="utf8",
    newline="\n",
)
scoop = {
    "version": version,
    "description": description,
    "homepage": REPO,
    "license": "MIT",
    "architecture": {
        "64bit": {
            "url": f"{REPO}/releases/download/v{version}/{windows}",
            "hash": sums[windows],
        }
    },
    "extract_dir": f"tautic-{version}",
    "bin": "bin\\tautic.exe",
    "checkver": {"github": REPO},
    "autoupdate": {
        "architecture": {
            "64bit": {
                "url": f"{REPO}/releases/download/v$version/tautic-$version-windows-x64.zip"
            }
        },
        "hash": {"url": "$baseurl/SHA256SUMS"},
        "extract_dir": "tautic-$version",
    },
}
(dist / "tautic.json").write_text(
    json.dumps(scoop, indent=4) + "\n", encoding="utf8", newline="\n"
)
for name in ("tautic.rb", "tautic.json"):
    sums[name] = hashlib.sha256((dist / name).read_bytes()).hexdigest()
(dist / "SHA256SUMS").write_text(
    "".join(f"{digest}  {name}\n" for name, digest in sums.items()),
    encoding="utf8",
    newline="\n",
)
