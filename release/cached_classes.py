"""The classes that Java has loaded and linked once, stored in lib/tautic.aot.

They make every command start faster. Java only uses the file with the same runtime
and the same JAR files, which it compares by size and time.
"""

import os
from pathlib import Path
import subprocess

# 2000-01-01 UTC. ZIP stores local times, so the Windows installers set this time again.
JAR_TIME = 946684800


def cache_classes(root):
    """Check one program with the packaged runtime and keep the classes."""
    for jar in (root / "lib").glob("*.jar"):
        os.utime(jar, (JAR_TIME, JAR_TIME))
    subprocess.run(
        java(root, f"-XX:AOTCacheOutput={root / 'lib/tautic.aot'}")
        + ["own", root / "examples/EchoServer.taut"],
        env=os.environ | {"TAUTIC_STDLIB": str(root / "stdlib"), "TAUTIC_PROOFS": "off"},
        check=True,
    )
    check_cached_classes(root)


def check_cached_classes(root):
    """Fail if Java cannot use the file."""
    options = (f"-XX:AOTCache={Path(root) / 'lib/tautic.aot'}", "-XX:AOTMode=on")
    subprocess.run(java(root, *options) + ["version"], check=True)


def java(root, *options):
    root = Path(root)
    program = root / "runtime/bin" / ("java.exe" if os.name == "nt" else "java")
    jars = sorted((root / "lib").glob("*.jar"), key=lambda jar: jar.name)
    classpath = os.pathsep.join(str(jar) for jar in jars)
    # Java refuses the file if this option differs from the one in the launchers.
    return [program, *options, "--enable-native-access=ALL-UNNAMED", "-cp", classpath, "tautic.Main"]
