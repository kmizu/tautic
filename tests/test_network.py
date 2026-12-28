"""Programs that use the network, on both sides, with the evaluator and as native code.

    python3 -m unittest discover -s tests    all tests here, or -k WORD for some
"""
import contextlib, os, select, shutil, socket, ssl, sys, threading, unittest

from native import PROGRAMS, WINDOWS, commands, directory, finish, running
from peers import HERE, Certificates, accepting, ask, http_server, line, raw, tls_server

MAC = sys.platform == "darwin"
KINDS = ("evaluator", "checks")
TLS12, TLS13 = ssl.TLSVersion.TLSv1_2, ssl.TLSVersion.TLSv1_3


def keys_of_programs():
    """The keys that programs have put into the store of Windows. One that was killed leaves its key there."""
    exit, keys, error = finish(["certutil", "-user", "-csp", "Microsoft Software Key Storage Provider", "-key"])
    assert exit == 0, keys + error
    return {word for word in keys.split() if word.endswith("-tautic")}


def echoed(s, data):
    """Sends data over TLS and reads as much at the same time. Python cannot do that with two threads on Windows."""
    sent, back = 0, b""
    while len(back) < len(data):
        reading, writing = [s], []
        if sent < len(data):
            try:
                sent += s.send(data[sent:sent + 65536])
                writing = [s]
            except ssl.SSLWantReadError:
                pass
            except ssl.SSLWantWriteError:
                writing = [s]
        try:
            if not (more := s.recv(65536)):
                break
            back += more
        except (ssl.SSLWantReadError, ssl.SSLWantWriteError):
            if not any(select.select(reading, writing, [], 60)):
                raise TimeoutError
    return back


class NetworkTest(unittest.TestCase):
    maxDiff = None

    @classmethod
    def setUpClass(cls):
        cls.place = directory()
        where = cls.place.__enter__()
        cls.addClassCleanup(cls.place.__exit__, None, None, None)
        cls.certificates = Certificates(where)

    def each(self, name):
        """Runs the rest of a test for each way to run a program."""
        with directory() as where:
            path = name if os.path.isabs(name) else f"{PROGRAMS}/{name}.taut"
            for kind, command in commands(path, where, KINDS).items():
                yield kind != "evaluator", command, where

    def test_tcp(self):
        for _, command, where in self.each("Network"):
            self.assertEqual(finish(command, os.path.join(where, "data"))[:2], (0, """40 rounds
written 3 255 not text 32 random refused
error: in use
peers 127.0.0.1 127.0.0.1
ok
<héllo>
< wörld>
error: timeout
error: invalid
5 bytes, 255 200
3 ready
0 ready
1 sent
<last!>
error: closed
error: timeout
error: closed
error: refused
error: invalid
error: unknown host
"""))
            if os.path.exists(os.path.join(where, "data")):
                os.remove(os.path.join(where, "data"))

    def test_tcp_as_an_effect(self):
        for _, command, _ in self.each("NetworkEffect"):
            self.assertEqual(finish(command)[:2], (0, "2\n1\nok\n4 bytes\n"))

    def test_tls(self):
        for native, command, _ in self.each("Tls"):
            # The long message is larger than what the system takes at once, but that is too slow for the evaluator.
            doublings = 15 if native else 3
            total = 0
            for n in range(100 << doublings):
                total = (total * 31 + (n % 100) * (n % 100) % 251) % 1000003
            expected = f"""error: untrusted
error: untrusted
error: invalid
error: invalid
error: failed
error: timeout
ok
error: invalid
0 ready
error: timeout
1 ready
<hé>
1 ready
<llo>
0 ready
1 ready
ok
<sum {total}>
<>
1 ready
ok
ok
<sum {total}>
<>
1 ready
ok
<cut>
error: closed
1 ready
"""
            for versions in [(TLS12, TLS13), (TLS12,)]:
                with tls_server(self.certificates, *versions) as (port, open_port):
                    self.assertEqual(finish(command, port, open_port, self.certificates.authority, doublings)[:2], (0, expected), versions)

    def test_serving_tls(self):
        c = self.certificates
        for native, command, _ in self.each("ServeTls"):
            before = keys_of_programs() if WINDOWS else set()
            with running(command, c.certificate, c.key, c.authority, c.second_certificate, c.second_key) as server:
                said = []
                while not (text := server.line()).startswith("port "):
                    self.assertIsNone(server.poll(), said)
                    said.append(text)
                port = int(text[5:])
                self.assertEqual(said, [
                    "error: invalid, error: invalid, ok", "error: failed", "0", "ready ", "ready 2", "error: failed", "ready 2", "ready 1", "127.0.0.1", "<welcome>",
                    "ok, error: invalid", "<still here>", "<>", "ready 1", "error: untrusted, refused", "ready 1", "ready 1", "127.0.0.1"])
                sent = bytes(i * i % 251 for i in range(1000000 if native else 3000))
                for version in [TLS12, TLS12 if native and MAC else TLS13]:
                    context = c.trusting(c.second_certificate)
                    context.minimum_version = context.maximum_version = version
                    with context.wrap_socket(socket.create_connection((HERE, port), 60), server_hostname="localhost") as s:
                        s.setblocking(False)
                        self.assertTrue(echoed(s, sent) == sent, version)
                        # Says the end, and does not wait for the server to say it too.
                        with contextlib.suppress(OSError):
                            s.unwrap()
                self.assertEqual(server.line(), "end")
                self.assertEqual(server.wait(), 0)
            if native and WINDOWS:
                self.assertEqual(keys_of_programs() - before, set())

    def test_connecting_in_the_background(self):
        for _, command, _ in self.each("Dial"):
            with tls_server(self.certificates) as (port, _):
                self.assertEqual(finish(command, port, self.certificates.authority)[:2], (0, """error: invalid, error: invalid
1 error: refused
error: closed
error: failed
1 127.0.0.1
127.0.0.1
<plain>
error: closed
error: pending
error: failed
0 ready
the other
127.0.0.1
<hello>
1 error: untrusted
1 error: timeout
100 of 100
error: closed
error: pending
"""))

    def talk(self, port, context=None):
        """Nine requests to HttpTalk.taut."""
        status, headers, text = ask(port, "GET", "/count", context=context)
        self.assertEqual((status, text), (200, "1"))
        self.assertIn("Date", headers)
        # The client waits until the server wants the body.
        s = socket.create_connection((HERE, port), 60)
        s = context.wrap_socket(s, server_hostname="localhost") if context else s
        with s:
            body = ("héllo" * 10000).encode()
            s.sendall(b"POST /echo HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nConnection: close\r\nContent-Length: %d\r\n\r\n" % len(body))
            self.assertEqual(line(s), "HTTP/1.1 100 Continue\r")
            self.assertEqual(line(s), "\r")
            s.sendall(body)
            answer = b""
            while data := s.recv(65536):
                answer += data
            head, _, text = answer.partition(b"\r\n\r\n")
            self.assertTrue(head.startswith(b"HTTP/1.1 201 "), head)
            self.assertTrue(text == b"POST " + body)
        status, headers, text = ask(port, "HEAD", "/count", context=context)
        self.assertEqual((status, text, headers["Content-Length"]), (200, "", "1"))
        status, headers, _ = ask(port, "GET", "/move", context=context)
        self.assertEqual((status, headers["Location"]), (303, "/count"))
        self.assertEqual(ask(port, "GET", "/wrong", context=context)[0], 500)
        self.assertEqual(ask(port, "POST", "/echo", "x" * 100001, context=context)[0], 413)
        # Two requests at once, and the second one in pieces.
        both = raw(port, "GET /count HTTP/1.1\r\nHost: a\r\n\r\nGET /none HT", "TP/1.1\r\nHost: a\r\nConnec", "tion: close\r\n\r\n", context=context)
        self.assertEqual([part[:3] for part in both.split("HTTP/1.1 ")[1:]], ["200", "404"], both)
        # An idle connection is closed after a second, and invalid input gets an answer.
        self.assertEqual(raw(port, context=context), "")
        self.assertTrue(raw(port, "GET /count HTTP/1.1\r\n\r\n", context=context).startswith("HTTP/1.1 400 "))
        # More connections than the server has places for: the idle ones make room.
        idle = [socket.create_connection((HERE, port)) for _ in range(6)]
        self.assertEqual(ask(port, "GET", "/count", context=context)[0], 200)
        for s in idle:
            s.close()
        self.assertEqual(ask(port, "GET", "/stop", context=context)[2], "bye")

    def test_http(self):
        for native, command, _ in self.each("HttpTalk"):
            with running(command, "serve") as server:
                self.talk(int(server.line()))
                self.assertEqual(server.line(), "9 requests")
                self.assertEqual(server.wait(), 0)

            large = 1000000 if native else 60000

            def answer(r):
                if r.path == "/large":
                    return 200, None, b"z" * large
                return 404 if r.path == "/none" else 200, {}, r.command.encode() + b" " + r.body

            with http_server(answer) as port, http_server(answer, self.certificates.serving()) as secret:
                out = finish(command, *[f"http://127.0.0.1:{port}{p}" for p in ["/a?b=c", "/none", "/echo", "/large"]], "ftp://a/", "http://127.0.0.1:1/",
                             f"https://localhost:{secret}/", f"roots={self.certificates.authority}", f"https://localhost:{secret}/a", f"https://localhost:{secret}/large",
                             f"https://127.0.0.1:{secret}/", f"https://localhost:{port}/", f"http://localhost:{port}/")[1]
                zs = f"200 {large} {'z' * 20}"
                self.assertEqual(out.splitlines(), [
                    "200 4 GET ", "404 4 GET ", "200 11 POST héllo", zs, "invalid address", "refused", "untrusted", "200 4 GET ", zs, "untrusted", "failed", "200 4 GET "])

    def test_https_server(self):
        c = self.certificates
        for _, command, _ in self.each("HttpTalk"):
            # A key that does not fit is a failure at the start.
            for key in [c.second_key, c.other_key]:
                self.assertEqual(finish(command, "serve", c.certificate, key)[:2], (0, "invalid\n"))
            with running(command, "serve", c.certificate, c.key, c.second_certificate, c.second_key) as server:
                port = int(server.line())
                # Clients that say nothing or do not know TLS hold up nobody.
                with socket.create_connection((HERE, port)), socket.create_connection((HERE, port)) as open_one:
                    open_one.sendall(b"GET /count HTTP/1.1\r\nHost: a\r\n\r\n")
                    old = c.trusting(c.authority)
                    self.assertEqual(ask(port, "GET", "/renew", context=old, headers={"Connection": "close"})[2], "new")
                    self.assertEqual(server.line(), "invalid ok")
                    with self.assertRaises(ssl.SSLError):
                        ask(port, "GET", "/count", context=old)
                self.talk(port, c.trusting(c.second_certificate))
                self.assertEqual(server.line(), "9 requests")
                self.assertEqual(server.wait(), 0)

    def test_an_answer_that_is_not_ready_holds_up_nobody(self):
        with directory() as where:
            shutil.copy(f"{PROGRAMS}/simulation/TurnTalk.taut", where)
            turns = os.path.join(where, "Turns.taut")
            with open(turns, "w") as f:
                f.write("object Turns {\n  import Prelude.*\n  import AppIO.*\n  import TurnTalk.*\n  def main: AppIO[Unit] = { everything }\n}\n")
            for _, command, _ in self.each(turns):
                with running(command) as server:
                    port = int(server.line())

                    def start(*requests):
                        s = socket.create_connection((HERE, port), 30)
                        s.sendall("".join(f"{r} HTTP/1.1\r\nHost: a\r\n\r\n" for r in requests).encode())
                        return s

                    def body(s, size):
                        head = b""
                        while not head.endswith(b"\r\n\r\n"):
                            byte = s.recv(1)
                            self.assertTrue(byte, head)
                            head += byte
                        self.assertTrue(head.startswith(b"HTTP/1.1 200 "), head)
                        text = b""
                        while len(text) < size and (more := s.recv(size - len(text))):
                            text += more
                        return text.decode()

                    # The second request of this client must wait for the answer to the first.
                    two, head = start("GET /wait", "GET /state"), start("HEAD /wait", "GET /state")
                    start("GET /wait").close()
                    other = start("GET /state")
                    self.assertEqual(body(other, 1), "0")
                    two.setblocking(False)
                    with self.assertRaises(BlockingIOError):
                        two.recv(1)
                    two.settimeout(30)
                    total, go = start("GET /sum"), start("GET /go")
                    self.assertEqual([body(total, 4), body(go, 4)], ["4950", "gone"])
                    self.assertEqual([body(two, 7), body(two, 1), body(head, 0), body(head, 1)], ["after 1", "1", "", "1"])
                    stop = start("GET /stop")
                    self.assertEqual(body(stop, 0), "")
                    self.assertEqual(server.wait(), 0)
                    for s in [two, head, other, total, go, stop]:
                        s.close()

    def test_many_requests_at_the_same_time(self):
        meeting = threading.Barrier(3)
        lock, now, most = threading.Lock(), 0, 0
        pause = threading.Event()

        def answer(r):
            nonlocal now, most
            with lock:
                now += 1
                most = max(most, now)
            # Answers only when three requests are here at the same time.
            meeting.wait(60) if r.path == "/meet" else pause.wait(0.05)
            with lock:
                now -= 1
            return 200, {}, f"{r.command} {len(r.body)}".encode()

        for _, command, _ in self.each("HttpTogether"):
            # `silent` accepts connections and never says anything, so that TLS cannot start.
            with http_server(answer) as port, http_server(answer, self.certificates.serving()) as secret, accepting(lambda *_: None) as silent:
                def run(*arguments):
                    return finish(command, *arguments)[1].splitlines()

                plain, hidden = f"http://127.0.0.1:{port}", f"https://localhost:{secret}"
                *lines, order = run(10, 10000, self.certificates.authority, f"https://localhost:{silent}/", f"{plain}/meet", f"{hidden}/meet", f"{plain}/meet",
                                    "ftp://a/", "http://127.0.0.1:1/", f"{hidden}/echo")
                self.assertEqual(lines, ["timeout", "200 5 GET 0", "200 5 GET 0", "200 5 GET 0", "invalid address", "refused", "200 11 POST 300000"])
                # The connection that never becomes private holds up nobody else.
                first, *numbers = order.split(" ")
                self.assertEqual((first, numbers[-1], sorted(numbers)), ("ended:", "0", [str(i) for i in range(7)]))
                most = 0
                self.assertEqual(run(2, 30000, "-", *[f"{plain}/a"] * 6)[:-1], ["200 5 GET 0"] * 6)
                self.assertEqual(most, 2)
                self.assertEqual(run(0, 30000, "-", *[f"{plain}/a"] * 3)[-1], "ended: 0 1 2")
                self.assertEqual(run(5, 1000, "-"), ["", "ended:"])

    def test_redirects_and_connections_that_stay_open(self):
        requests = []

        def site(name, context=None):
            """Answers with the number of the connection and what arrived. The path can ask for something else."""
            def handle(s, number):
                s = context.wrap_socket(s, server_side=True) if context else s
                count = 0
                while start := line(s).rstrip("\r"):
                    headers = {}
                    while header := line(s).rstrip("\r"):
                        key, value = header.split(": ", 1)
                        headers[key.lower()] = value
                    body = b""
                    while len(body) < int(headers.get("content-length", 0)):
                        body += s.recv(int(headers["content-length"]) - len(body))
                    method, target, _ = start.split(" ")
                    requests.append(f"{method} {target}")
                    if target == "/drop" and count > 0:
                        break
                    count += 1
                    status, extra = "200", ""
                    if target.startswith("/to/") and "?" in target:
                        status, place = target[4:].split("?", 1)
                        extra = f"Location: {place}\r\n"
                    elif target == "/loop":
                        status, extra = "302", "Location: loop\r\n"
                    elif target == "/last":
                        extra = "Connection: close\r\n"
                    known = [headers[k] for k in ["authorization", "x-own", "content-type"] if k in headers]
                    told = " ".join([f"{name}{number}", method, target, *known, body.decode()]).strip()
                    after = "HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nevil" if target == "/junk" else ""
                    s.sendall(f"HTTP/1.1 {status} Fine\r\n{extra}Content-Length: {len(told.encode())}\r\n\r\n{'' if method == 'HEAD' else told}{after}".encode())
                    if target in ("/bye", "/last"):
                        break
                # Other threads may refer to the socket.
                s.shutdown(socket.SHUT_RDWR)
                s.close()

            return accepting(handle)

        for _, command, _ in self.each("HttpFollow"):
            with site("a") as one, site("b") as two, site("s", self.certificates.serving()) as three:
                a, b, s = f"http://127.0.0.1:{one}", f"http://127.0.0.1:{two}", f"https://localhost:{three}"

                def run(limit, *items):
                    requests.clear()
                    return finish(command, limit, self.certificates.authority, *items)[1].splitlines()

                own = "secret own text/plain"
                # The first connection to `a` serves all requests there, and the password does not go to `b`.
                self.assertEqual(run(
                    3, f"GET 0 {a}/to/302?/x", f"GET 5 {a}/to/302?/x", f"POST 5 {a}/to/301?x", f"POST 5 {a}/to/307?/x", f"POST 5 {a}/to/303?/x", f"HEAD 5 {a}/to/303?/x",
                    f"PUT 5 {a}/to/308?{b}/x", f"GET 5 {b}/to/302?{a}/x", f"GET 2 {a}/loop", f"GET 5 {s}/to/302?{a}/x", f"GET 5 {a}/to/302?{s}/x", f"GET 5 {a}/to/302?ftp://x/"), [
                    f"{a}/to/302?/x 302 a1 GET /to/302?/x {own}",
                    f"{a}/x 200 a1 GET /x {own}",
                    f"{a}/to/x 200 a1 GET /to/x secret own",
                    f"{a}/x 200 a1 POST /x {own} data",
                    f"{a}/x 200 a1 GET /x secret own",
                    f"{a}/x 200 ",
                    f"{b}/x 200 b1 PUT /x own text/plain data",
                    f"{a}/x 200 a1 GET /x own text/plain",
                    f"{a}/loop 302 a1 GET /loop {own}",
                    f"{s}/to/302?{a}/x 302 s1 GET /to/302?{a}/x {own}",
                    f"{s}/x 200 s1 GET /x own text/plain",
                    f"{a}/to/302?ftp://x/ 302 a1 GET /to/302?ftp://x/ {own}"])
                # A closed connection: noticed after a wait, at once by the answer to a GET, and never by sending a POST twice.
                self.assertEqual(run(1, f"GET 0 {a}/bye", "wait", f"POST 0 {a}/x", f"GET 0 {a}/drop", f"POST 0 {a}/drop", f"GET 0 {a}/last", f"GET 0 {a}/junk", f"GET 0 {a}/x"), [
                    f"{a}/bye 200 a2 GET /bye {own}", f"{a}/x 200 a3 POST /x {own} data", f"{a}/drop 200 a4 GET /drop {own}", f"{a}/drop closed",
                    f"{a}/last 200 a5 GET /last {own}", f"{a}/junk 200 a6 GET /junk {own}", f"{a}/x 200 a7 GET /x {own}"])
                self.assertEqual(requests.count("POST /drop"), 1)
                # One place for two sites: the older connection makes room.
                self.assertEqual([r.split(" ")[2] for r in run(1, f"GET 0 {a}/x", f"GET 0 {b}/x", f"GET 0 {a}/x")], ["a8", "b2", "a9"])
                together = [r.split(" ")[:3] for r in run(3, "all", *[f"GET 1 {a}/to/302?/{i}" for i in range(30)])]
                self.assertEqual([r[:2] for r in together], [[f"{a}/{i}", "200"] for i in range(30)])
                self.assertLessEqual({r[2] for r in together}, {"a10", "a11", "a12"})


if __name__ == "__main__":
    unittest.main()
