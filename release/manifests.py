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
portable = f"tautic-cli-{version}.tar.gz"
windows = f"tautic-{version}-windows-x64.zip"
expected = [portable, windows] + [
    f"tautic-{version}-{target}.tar.gz"
    for target in ("linux-x64", "linux-arm64", "macos-x64", "macos-arm64")
]
if missing := [name for name in expected if name not in sums]:
    raise SystemExit(f"missing packages: {missing}")
description = "Programming language and proof assistant with a small trusted kernel"

# Homebrew already provides Java, and it rewrites binaries during installation.
# The portable package avoids both a second runtime and the rewriting.
(dist / "tautic.rb").write_text(
    f'''class Tautic < Formula
  desc "{description}"
  homepage "{REPO}"
  url "{REPO}/releases/download/v{version}/{portable}"
  version "{version}"
  sha256 "{sums[portable]}"
  license "MIT"

  depends_on "openjdk@25"

  def install
    libexec.install Dir["*"]
    (bin/"tautic").write_env_script libexec/"bin/tautic",
                                    PATH: "#{{Formula["openjdk@25"].opt_bin}}:$PATH"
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
    "post_install": "Get-ChildItem \"$dir\\lib\\*.jar\" | ForEach-Object "
    "{ $_.LastWriteTimeUtc = [DateTime]::new(2000, 1, 1, 0, 0, 0, [DateTimeKind]::Utc) }",
    "bin": "bin\\tautic.cmd",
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
