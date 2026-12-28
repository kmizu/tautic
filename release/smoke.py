"""Exercise the actual distribution outside the source tree, without sbt."""

import json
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
    os.environ["TAUTIC_HOME"] = str(Path(tmp) / "home")
    if windows:
        system = [str(Path(os.environ["SystemRoot"]) / "System32")]
    else:
        # /usr/bin can contain sbt. Expose only the utility used by the shell launcher.
        tools = Path(tmp) / "tools"
        tools.mkdir()
        (tools / "dirname").symlink_to(shutil.which("dirname") or "/usr/bin/dirname")
        system = [str(tools)]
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
    health = json.loads(run(cli, "doctor", "--json"))
    if not health["ok"] or health["version"] != version:
        raise RuntimeError(f"distribution health check failed: {health}")
    library = next(c for c in health["checks"] if c["name"] == "stdlib")
    if Path(library["detail"]).resolve() != (root / "stdlib/Prelude.taut").resolve():
        raise RuntimeError(f"unexpected standard library: {library}")
    request = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {
        "name": "check", "arguments": {"source": "import BigUInt.*\n#eval 6z * 7z"}}})
    answer = subprocess.run([cli, "mcp"], cwd=tmp, input=request + "\n", text=True, encoding="utf8",
                            stdout=subprocess.PIPE, check=True).stdout
    if json.loads(answer)["result"]["content"][0]["text"] != "OK: verified without axioms\n2: #eval 42z":
        raise RuntimeError(f"unexpected MCP answer: {answer}")
    if not run(cli, "guide", "proofs").startswith("#"):
        raise RuntimeError("the guide is missing from the distribution")
    project = Path(tmp) / "target" / "test project"
    cache = project / ".bloop" / "classes"
    cache.mkdir(parents=True)
    (cache / "Old.taut").write_text("invalid syntax", encoding="utf8")
    verify = [cli, "verify-project", str(project), "--strict", "--json"]
    empty = subprocess.run(verify, cwd=tmp, text=True, encoding="utf8", stdout=subprocess.PIPE)
    report = json.loads(empty.stdout)
    if empty.returncode != 1 or report["ok"] or report["fileCount"] or not report.get("error"):
        raise RuntimeError(f"empty project incorrectly reported: {report}")
    (project / "Main.taut").write_text("def answer = { 42z }", encoding="utf8")
    report = json.loads(run(*verify))
    if not report["ok"] or report["fileCount"] != 1 or len(report["files"]) != 1:
        raise RuntimeError(f"unexpected project sources: {report}")
    run(
        cli,
        "check",
        "tautic-" + version + "/examples/ScalaStyle.taut",
        "--strict",
        "--total",
    )
    src = "tautic-" + version + "/examples/Symbols.taut"
    direct = run(cli, "run", src)
    if not windows:  # Tautic also finds the LLVM installer's directory there.
        missing = subprocess.run([cli, "compile", src, "-o", "symbols"], cwd=tmp, capture_output=True,
                                 text=True, encoding="utf8")
        if missing.returncode != 1 or "tautic toolchain install" not in missing.stdout + missing.stderr:
            raise RuntimeError(f"unexpected answer without a compiler: {missing}")
    run(cli, "toolchain", "install")
    exe = ".exe" if windows else ""
    run(cli, "compile", src, "-o", "symbols" + exe)
    compiled = run(str(Path(tmp) / ("symbols" + exe)))
    if direct != "4" or compiled != direct:
        raise RuntimeError((direct, compiled))

    app = Path(tmp) / "verified app"
    run(cli, "init", str(app))
    help_result = subprocess.run([cli, "run", "--help"], cwd=app, capture_output=True)
    if help_result.returncode or not help_result.stdout.startswith(b"Usage:"):
        raise RuntimeError("unexpected execution while requesting help")
    run(cli, "build", str(app))
    cases = json.loads(run(cli, "test", str(app), "--json"))
    if not cases["ok"] or len(cases["tests"]) != 2:
        raise RuntimeError(cases)
    run(cli, "test", "tautic-" + version + "/examples/VerifiedNote.taut", "--strict", "--total")
    for app_name in ("SalesReport", "StockCheck"):
        run(cli, "test", f"tautic-{version}/examples/{app_name}.taut", "--strict", "--total")
    if (Path(tmp) / "note.txt").exists():
        raise RuntimeError("test modified the real filesystem")
    suite = app / "src/Main.test.json"
    original = suite.read_text(encoding="utf8")
    suite.write_text(original.replace("Alice: 5000", "Alice: 4999"), encoding="utf8")
    mismatch = subprocess.run([cli, "test", "--json"], cwd=app, capture_output=True, text=True, encoding="utf8")
    failure = json.loads(mismatch.stdout)
    if (mismatch.returncode != 1 or failure["ok"] or not failure["tests"][0]["ok"]
            or "Alice: 5000" not in failure["tests"][1]["errors"][0]):
        raise RuntimeError(f"expected one output mismatch: {failure}")
    suite.write_text(original, encoding="utf8")
    if run(cli, "run", str(app), "--", "--stdlib", "unused") != "--stdlib: 5000":
        raise RuntimeError("application arguments were interpreted as CLI flags")
    direct = subprocess.check_output([cli, "run", "--", "Alice"], cwd=app, text=True).strip()
    run(cli, "compile", str(app))
    compiled = run(str(app / ("dist/Main" + exe)), "Alice")
    if direct != "Alice: 5000" or compiled != direct:
        raise RuntimeError((direct, compiled))

    (app / "src").rename(app / "custom source")
    manifest = app / "tautic.toml"
    manifest.write_text(manifest.read_text(encoding="utf8").replace('src = "src"', 'src = "custom source"'),
                        encoding="utf8")
    if run(cli, "run", str(app)) != "Total: 5000":
        raise RuntimeError("custom project source or default arguments ignored")
    entry = app / "custom source/Main.taut"
    entry.write_text("object Main { partial def main: BigUInt = { 1 } }", encoding="utf8")
    for command in ([cli, "run"], [cli, "compile"]):
        failure = subprocess.run(command, cwd=app, capture_output=True, text=True, encoding="utf8")
        if failure.returncode != 1 or "partial" not in failure.stderr.lower():
            raise RuntimeError(f"total policy not enforced: {failure}")
