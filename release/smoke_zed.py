"""Run the packaged Zed component offline with a minimal extension host (wasmtime 51)."""

import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import zipfile

import wasmtime
from wasmtime import component

version = os.environ["VERSION"]
windows = os.name == "nt"
SYSTEM = "windows" if windows else "mac" if sys.platform == "darwin" else "linux"
arm = platform.machine().lower() in ("arm64", "aarch64")
TARGET = f"{'macos' if SYSTEM == 'mac' else SYSTEM}-{'arm64' if arm else 'x64'}"


def rpc(method, params, request_id=None):
    message = {"jsonrpc": "2.0", "method": method, "params": params}
    if request_id is not None:
        message["id"] = request_id
    body = json.dumps(message).encode()
    return f"Content-Length: {len(body)}\r\n\r\n".encode() + body


def exercise_lsp(command, work):
    uri = (work / "Signature check.taut").as_uri()
    line = "def answer: BigInt = { combine(40z, 2z) }"
    source = "import Prelude.*\ndef combine(left: BigInt, right: BigInt): BigInt = { left + right }\n" + line
    messages = [
        rpc("initialize", {"rootUri": work.as_uri(), "capabilities": {}}, 1),
        rpc("initialized", {}),
        rpc("textDocument/didOpen", {"textDocument": {
            "uri": uri, "text": source, "version": 1, "languageId": "tautic"}}),
        rpc("textDocument/signatureHelp", {"textDocument": {"uri": uri},
            "position": {"line": 2, "character": line.index("2z")}}, 2),
        rpc("shutdown", None, 3),
        rpc("exit", None),
    ]
    output = subprocess.check_output(
        [command.command, *command.args], cwd=work, env={**os.environ, **dict(command.env)},
        input=b"".join(messages), timeout=60)
    replies = []
    while output:
        header, data = output.split(b"\r\n\r\n", 1)
        size = int(header.split(b":", 1)[1])
        replies.append(json.loads(data[:size]))
        output = data[size:]
    init, diagnostics, hint, shutdown = replies
    assert init["result"]["capabilities"]["signatureHelpProvider"]
    assert diagnostics["params"]["diagnostics"] == [], diagnostics
    assert hint["id"] == 2 and hint["result"]["activeParameter"] == 1, hint
    assert hint["result"]["signatures"][0]["label"] == "combine(left: BigInt, right: BigInt): BigInt"
    assert shutdown["id"] == 3 and shutdown["result"] is None


def exercise_extension(work, engine, package):
    programs = {}
    settings = {}
    downloads = []

    def download(ctx, url, path, kind):
        filename = f"tautic-{version}-{TARGET}.{'zip' if windows else 'tar.gz'}"
        assert url == f"https://github.com/tautic-lang/tautic/releases/download/v{version}/{filename}", url
        assert kind == ("zip" if windows else "gzip-tar") and path == f"download-{version}"
        downloads.append(url)
        shutil.unpack_archive(Path("dist") / filename, work / path)

    def which(ctx, tree, name):
        tree.drop(ctx)
        return programs.get(name)

    with wasmtime.Store(engine) as store, component.Linker(engine) as linker:
        wasi = wasmtime.WasiConfig()
        wasi.preopen_dir(str(work), ".")
        wasi.env = [("PWD", work.as_posix())]
        wasi.inherit_stderr()
        store.set_wasi(wasi)
        linker.add_wasip2()
        with linker.root() as host:
            for i, name in enumerate(["worktree", "project", "key-value-store"], 1):
                host.add_resource(name, component.ResourceType.host(i), lambda *_: None)
            for name in package.type.imports(engine):
                if name.startswith("zed:"):
                    with host.add_instance(name) as interface:
                        if name.startswith("zed:extension/platform"):
                            interface.add_func("current-platform", lambda *_: (SYSTEM, "aarch64" if TARGET.endswith("arm64") else "x8664"))
            host.add_func("get-settings", lambda *_: component.Variant("ok", json.dumps(settings)))
            host.add_func("[method]worktree.id", lambda ctx, tree: tree.drop(ctx) or 1)
            host.add_func("[method]worktree.which", which)
            host.add_func("download-file", download)
            host.add_func("set-language-server-installation-status", lambda *_: None)
        instance = linker.instantiate(store, package)

        def call(name, *args):
            func = instance.get_func(store, name)
            result = func(store, *args)
            func.post_return(store)
            return result

        def launch():
            return call("language-server-command", "tautic", component.ResourceHost.borrow(1, 1))

        call("init-extension")
        programs["tautic"] = "/local/tautic"
        settings["binary"] = {"path": "/custom/tautic"}
        assert launch().command == "/custom/tautic"
        settings.clear()
        assert launch().command == "/local/tautic"
        programs.clear()
        assert not downloads
        installed = launch()
        assert not isinstance(installed, str), installed
        cache = work / f"runtime-{version}"
        assert installed.command == (cache / "bin" / ("tautic.exe" if windows else "tautic")).as_posix()
        assert launch().args == installed.args and len(downloads) == 1
        (cache / "stdlib" / "Prelude.taut").unlink()
        repaired = launch()
        assert not isinstance(repaired, str), repaired
        assert len(downloads) == 2 and (cache / "stdlib" / "Prelude.taut").is_file()
        exercise_lsp(repaired, work)


def run_task(tasks, base):
    windows = os.name == "nt"
    shell = "powershell.exe" if windows else "/bin/sh"
    task, test = [t for t in tasks if t["shell"]["program"] == shell]
    assert task["env"]["TAUTIC_SOURCE"] == "$ZED_FILE" and "tautic-main" in task["tags"]
    source = base / "Run example.taut"
    shutil.copyfile("examples/Symbols.taut", source)
    env = dict(os.environ, LOCALAPPDATA=str(base), XDG_DATA_HOME=str(base),
               HOME=str(base), TAUTIC_SOURCE=str(source))
    env.pop("TAUTIC_STDLIB", None)
    env["PATH"] = os.pathsep.join(
        d for d in os.get_exec_path() if Path(d).is_absolute()
        and not any((Path(d) / n).is_file() for n in ("tautic", "tautic.cmd", "tautic.exe"))
    )
    flags = ["-NoProfile", "-NonInteractive", "-Command"] if windows else ["-c"]
    output = subprocess.check_output([shell, *flags, task["command"]], env=env,
                                     cwd=base, text=True, timeout=60)
    assert output.strip() == "4", output
    source.with_suffix(".test.json").write_text(json.dumps([{"name":"four","stdout":"4\n"}]))
    output = subprocess.check_output([shell, *flags, test["command"]], env=env,
                                     cwd=base, text=True, timeout=60)
    assert "1/1 passed" in output, output


with zipfile.ZipFile(sys.argv[1] if len(sys.argv) > 1 else "target/tautic-zed.zip") as archive:
    wasm = archive.read("tautic/extension.wasm")
    tasks = json.loads(archive.read("tautic/languages/tautic/tasks.json"))
with tempfile.TemporaryDirectory(prefix="Tautic Zed ") as folder, wasmtime.Engine() as engine:
    base = Path(folder).resolve()
    data = {"win32": "Zed", "darwin": "Library/Application Support/Zed"}.get(sys.platform, "zed")
    work = base / data / "extensions/work/tautic"
    work.mkdir(parents=True)
    exercise_extension(work, engine, component.Component(engine, wasm))
    run_task(tasks, base)
print("PASS Zed WASM launcher selection, prerequisites, install, reuse, repair, signature help and run task")
