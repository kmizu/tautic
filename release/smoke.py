"""Exercise the actual distribution outside the source tree, without sbt."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

version = os.environ["VERSION"]
windows = os.name == "nt"
archive = Path("dist") / ("tautic-cli-" + version + (".zip" if windows else ".tar.gz"))
with tempfile.TemporaryDirectory(prefix="Tautic CLI ") as tmp:
    root = Path(tmp) / ("tautic-" + version)
    shutil.unpack_archive(archive, tmp)
    os.environ.pop("TAUTIC_STDLIB", None)
    os.environ.pop("CLASSPATH", None)
    system = (
        [str(Path(os.environ["SystemRoot"]) / "System32")]
        if windows
        else ["/usr/bin", "/bin"]
    )
    os.environ["PATH"] = os.pathsep.join(
        [str(root / "bin"), str(Path(os.environ["JAVA_HOME"]) / "bin"), *system]
    )
    if shutil.which("sbt"):
        raise RuntimeError("unexpected sbt")
    cli = shutil.which("tautic.cmd" if windows else "tautic")
    if not cli:
        raise RuntimeError("missing executable")

    def run(*args):
        result = subprocess.check_output(
            args, cwd=tmp, text=True, encoding="utf8"
        ).strip()
        print(result, flush=True)
        return result

    run("java", "-version")
    run(
        cli,
        "check",
        "tautic-" + version + "/examples/ScalaStyle.taut",
        "--strict",
        "--total",
    )
    src = "tautic-" + version + "/examples/Symbols.taut"
    direct = run(cli, "run", src)
    run(cli, "compile", src, "--backend", "jvm", "-o", "symbols.jar")
    compiled = run("java", "-jar", "symbols.jar")
    if direct != "4" or compiled != direct:
        raise RuntimeError((direct, compiled))
