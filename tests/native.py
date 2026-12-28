"""Compiles and runs programs for the tests."""
import contextlib, os, re, subprocess, sys, tempfile, threading

from snapshot import ENV, ROOT, TAUTIC

WINDOWS = os.name == "nt"
LINUX = sys.platform == "linux"
# On Linux, CI has everything that the tests need. A test without it fails there instead of being skipped.
REQUIRED = LINUX and os.environ.get("TAUTIC_REQUIRE_NATIVE") == "true"
PROGRAMS = f"{ROOT}/tests/programs"
SANITIZERS = ["-fsanitize=address,undefined", "-fno-sanitize=alignment", "-fno-sanitize-recover=all", "-mllvm", "-asan-use-private-alias=0"]
# With checks, a program fails if a block is still allocated at the end, and with TAUTIC_SANITIZE=true also after a wrong access
# to memory. Only without them it uses the allocator of the runtime.
FLAGS = {"checks": ["-DTAUT_CHECK", *(SANITIZERS if os.environ.get("TAUTIC_SANITIZE") == "true" else [])], "plain": [], "dev": []}

_home = tempfile.TemporaryDirectory(prefix="tautic-home-", ignore_cleanup_errors=True)


def environment(kind):
    """`clang` adds the options in this variable by itself. Each kind has its own compiled runtime."""
    options = " ".join(f"+{flag}" for flag in FLAGS[kind])
    # Without a toolchain, the clang of the system is used.
    return {**ENV, "TAUTIC_HOME": os.path.join(_home.name, "checks" if FLAGS[kind] else "plain"), **({"CCC_OVERRIDE_OPTIONS": f"#{options}"} if options else {})}


def build(file, out, kind="checks", libraries=""):
    """Compiles `file` and returns the path of the program. The linker also looks for libraries in the folder `libraries`."""
    out = os.path.join(out, f"{os.path.basename(file)[:-5]}-{kind}.exe")
    done = subprocess.run([TAUTIC, "compile", file, "-o", out, *(["--dev"] if kind == "dev" else [])], cwd=ROOT, env=environment(kind) | ({"LIB" if WINDOWS else "LIBRARY_PATH": libraries} if libraries else {}), capture_output=True)
    assert done.returncode == 0, f"{file}: {done.stdout.decode()}{done.stderr.decode()}"
    return out


def commands(file, out, kinds=("evaluator", "checks", "plain")):
    """The commands that run a program in different ways."""
    return {kind: [TAUTIC, "run", file, "--"] if kind == "evaluator" else [build(file, out, kind)] for kind in kinds}


@contextlib.contextmanager
def directory():
    with tempfile.TemporaryDirectory(prefix="tautic-test-", ignore_cleanup_errors=True) as where:
        yield os.path.realpath(where)


def settled(errors):
    """When several children fail at the same time, any of them can be the one that a program reports."""
    return re.sub(r"(Unhandled Fail effect: child:).*", r"\1...", errors)


def finish(command, *args, cwd=None, env=None, stdin=b""):
    """Runs a program to its end. Gives the exit code, the output and the errors."""
    done = subprocess.run([*command, *map(str, args)], cwd=cwd, env={**ENV, **(env or {})}, input=stdin, capture_output=True, timeout=300)
    return done.returncode, *(text.decode().replace("\r\n", "\n") for text in (done.stdout, done.stderr))


@contextlib.contextmanager
def running(command, *args, cwd=None, env=None):
    """Runs a program next to the test and stops it at the end. `line` waits for its next line."""
    program = subprocess.Popen([*command, *map(str, args)], cwd=cwd, env={**ENV, **(env or {})}, stdout=subprocess.PIPE)
    program.line = lambda: program.stdout.readline().decode().rstrip("\r\n")
    limit = threading.Timer(300, program.kill)
    limit.start()
    try:
        yield program
    finally:
        limit.cancel()
        program.kill()
        program.wait()
        program.stdout.close()
