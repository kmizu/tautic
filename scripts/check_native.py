"""Linux regression probe. Generate target/streamsum.c and target/counter.c per ROADMAP.md first."""

import random
import subprocess as sp
import tempfile
from pathlib import Path

with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp)

    def build(src, name):
        path = d / (name + ".c")
        path.write_text(src)
        sp.run(
            [
                "gcc",
                "-O1",
                "-g",
                "-std=c11",
                "-no-pie",
                "-fsanitize=address,undefined",
                "-fno-sanitize-recover=all",
                "-Werror=implicit-function-declaration",
                str(path),
                "-o",
                str(d / name),
            ],
            check=True,
        )
        return d / name

    stream = Path("target/streamsum.c").read_text()
    exe = build(stream, "stream")
    path = d / "text"
    for data, out, code in [
        (b"1\r\n" * 100000, b"100000", 0),
        (b"1\n" * 32768 + b"no\n1", b"", 1),
        (b"1\n" * 600 + b"\xf4\x90\x80\x80", b"", 1),
    ]:
        path.write_bytes(data)
        p = sp.run([exe, path], capture_output=True)
        assert (p.returncode, p.stdout.strip()) == (code, out) and (
            not p.stderr
            or p.stderr == b"Unhandled Fail effect: Read failed or invalid number\n"
        ), p
    print("stream OK")
    exe = build(Path("target/counter.c").read_text(), "counter")
    for i in range(15):
        path.write_bytes(b"0")
        procs = [
            sp.Popen([exe, path, "0"], stdout=sp.PIPE, stderr=sp.PIPE) for k in range(2)
        ]
        results = [p.communicate(timeout=10) for p in procs]
        assert all(p.returncode == 0 for p in procs), results
        assert (
            sorted(results) == [(b"Committed 1\n", b""), (b"Retried 2\n", b"")]
            and path.read_bytes() == b"2"
        ), results
    print("15 simultaneous pairs OK")
    exe = build(
        "#define main stream_main\n"
        + stream
        + "\n#undef main\n"
        + r"""
int main(void) {
  atexit(taut_sweep);
  char x[600],y[600];
  while(scanf("%599s%599s",x,y)==2) {
    taut_val_t a = taut_str_to_z(taut_str(x)), b = taut_str_to_z(taut_str(y));
    taut_val_t z[] = {taut_z_add(a,b),taut_z_sub(a,b),taut_z_mul(a,b),taut_z_div(a,b),taut_z_rem(a,b),taut_z_mod(a,b)};
    for (int i = 0; i < 6; ++i) { taut_print_val(z[i]); putchar(' '); }
    int c = taut_z_cmp(a,b);
    printf("%d\n",(c>0)-(c<0));
    taut_collect(a,b,taut_unit());
  }
  return 0;
}
""",
        "arith",
    )
    rng = random.Random(407)

    def num():
        return rng.choice([-1, 1]) * rng.getrandbits(
            rng.choice([1, 10, 63, 64, 65, 72, 110, 256, 512, 1000])
        )

    m = 1 << 63
    vals = [-m - 1, -m, -m + 1, -1, 0, 1, m - 1, m, m + 1, -(10**100), 10**100]
    cases = [(a, b) for a in vals for b in vals] + [(num(), num()) for _ in range(2000)]
    proc = sp.run(
        [exe],
        input="".join(f"{a} {b}\n" for a, b in cases),
        text=True,
        capture_output=True,
    )
    assert not proc.returncode and not proc.stderr, proc.stderr[:800]
    for (a, b), row in zip(cases, proc.stdout.splitlines(), strict=True):
        # Unlike Python //, Tautic truncates toward zero.
        q = 0 if not b else abs(a) // abs(b) * (-1 if a * b < 0 else 1)
        expected = [
            a + b,
            a - b,
            a * b,
            q,
            a - b * q if b else 0,
            a % abs(b) if b else 0,
            (a > b) - (a < b),
        ]
        assert list(map(int, row.split())) == expected, (a, b, row, expected)
    print(len(cases), "signed pairs match Python incl 1000-bit operands")
