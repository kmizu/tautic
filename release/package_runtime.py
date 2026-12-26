"""Combine the portable CLI with a Java runtime for the current platform.

Run from the repo root after package_cli.py, on each target platform. JAVA_HOME
must point to JDK 25: jlink can only build for the platform it runs on, because
recent JDKs no longer include the jmods needed for another one.
"""

import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile
import zipfile

from cached_classes import cache_classes

# From `jdeps --print-module-deps` on lib/*.jar. zipfs and charsets are loaded by
# name, for class path access and for consoles that do not use UTF-8.
MODULES = (
    "java.base,java.logging,java.management,"
    "jdk.charsets,jdk.httpserver,jdk.unsupported,jdk.zipfs"
)
SYSTEMS = {"Linux": "linux", "Darwin": "macos", "Windows": "windows"}
MACHINES = {"x86_64": "x64", "amd64": "x64", "aarch64": "arm64", "arm64": "arm64"}

version = os.environ["VERSION"]
target = f"{SYSTEMS[platform.system()]}-{MACHINES[platform.machine().lower()]}"
windows = target.startswith("windows")
name = f"tautic-{version}"
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp) / name
    with tarfile.open(f"dist/tautic-cli-{version}.tar.gz") as portable:
        portable.extractall(tmp, filter="data")
    jlink = Path(os.environ["JAVA_HOME"], "bin", "jlink.exe" if windows else "jlink")
    subprocess.run(
        [jlink, "--add-modules", MODULES, "--output", root / "runtime"]
        + ["--strip-java-debug-attributes", "--no-header-files", "--no-man-pages"]
        + ["--compress", "zip-6"],
        check=True,
    )
    cache_classes(root)
    readme = root / "README.txt"
    text = readme.read_text(encoding="utf8")
    required = "Requires JDK 25 on PATH. No sbt,"
    if required not in text or "The JDK is not bundled." not in text:
        raise ValueError("README.txt no longer describes the Java requirement")
    text = text.replace(required, "Java is included in runtime/. No JDK, sbt,")
    text = text.replace(
        "The JDK is not bundled.",
        "runtime/ is built from\nOpenJDK (GPLv2 with the Classpath Exception). "
        "See runtime/legal/ for licenses\nand https://github.com/openjdk/jdk25u for sources.",
    )
    readme.write_text(text, encoding="utf8", newline="\n")
    if windows:
        out = Path(f"dist/{name}-{target}.zip")
        # The portable files are dated 1970, which ZIP can only store as 1980.
        with zipfile.ZipFile(
            out, "w", zipfile.ZIP_DEFLATED, strict_timestamps=False
        ) as archive:
            for path in sorted(root.rglob("*")):
                if path.is_file():
                    archive.write(path, path.relative_to(tmp))
    else:
        out = Path(f"dist/{name}-{target}.tar.gz")

        def anonymous(entry):
            entry.uid = entry.gid = 0
            entry.uname = entry.gname = ""
            return entry

        with tarfile.open(out, "w:gz") as archive:
            archive.add(root, name, filter=anonymous)
    print(out, f"{out.stat().st_size / 1e6:.1f} MB")
