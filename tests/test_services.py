"""Programs that serve others or keep data: the larger examples, databases, other programs and libraries of C."""
import glob, hashlib, hmac, itertools, json, os, re, shutil, signal, socket, ssl, subprocess, sys, threading, time, unittest, urllib.parse
from concurrent.futures import ThreadPoolExecutor

from native import LINUX, PROGRAMS, REQUIRED, WINDOWS, build, commands, directory, finish, running
from peers import HERE, Certificates, ask, http_server
from snapshot import ENV, ROOT, TAUTIC

EXAMPLES = f"{ROOT}/examples"
KINDS = ("evaluator", "checks")
FORM = {"Content-Type": "application/x-www-form-urlencoded"}


class ServerTest(unittest.TestCase):
    def test_echo_server(self):
        with directory() as where, running([build(f"{EXAMPLES}/EchoServer.taut", where)]) as server:
            port = int(server.line().removeprefix("listening at port "))
            clients = [socket.create_connection((HERE, port), 60) for _ in range(3)]
            for i, client in reversed(list(enumerate(clients))):
                client.sendall(bytes([i, 255]))
                self.assertEqual(client.recv(1) + client.recv(1), bytes([i, 255]))
                client.close()

    def test_sales_server(self):
        total = (200, '{"total":"1.70","shops":[{"shop":"大阪, 北","total":"2.20"},{"shop":"B","total":"-0.50"}]}')
        with directory() as where:
            app, book = build(f"{EXAMPLES}/sales-server/src/Main.taut", where), os.path.join(where, "sales.csv")

            def serving(talk):
                with running([app, book, "0"]) as server:
                    port = int(re.search(r":(\d+)/totals$", server.line())[1])

                    def send(path, body=None):
                        status, _, text = ask(port, "GET" if body is None else "POST", path, body)
                        return status, text
                    talk(send)

            def first(send):
                self.assertEqual(send("/totals"), (200, '{"total":"0.00","shops":[]}'))
                self.assertEqual(send("/sales", 'amount,shop,date\n1.20,"大阪, 北",2026-12-01\n-0.5,B,2026-12-02\n1,"大阪, 北",2026-12-03\n'), (201, '{"added":3}'))
                self.assertEqual(send("/totals"), total)
                # One bad line refuses the whole file.
                self.assertEqual(send("/sales", "date,shop,amount\n2026-12-01,A,1\n2026-02-29,A,1\n"), (400, '{"error":"record 3: invalid date"}'))
                self.assertEqual(send("/sales", "date,shop,amount\n"), (400, '{"error":"no sales"}'))
                self.assertEqual(send("/totals?since=2026-12-02&until=2026-12-02"), (200, '{"total":"-0.50","shops":[{"shop":"B","total":"-0.50"}]}'))
                self.assertEqual([send("/totals?until=yesterday")[0], send("/totals", "")[0], send("/other")[0]], [400, 405, 404])

            def second(send):
                self.assertEqual(send("/totals"), total)
                os.remove(book)
                os.mkdir(book)
                self.assertEqual(send("/sales", "date,shop,amount\n2026-12-01,A,1\n"), (500, '{"error":"cannot write the file"}'))
                self.assertEqual(send("/totals"), total)

            serving(first)
            serving(second)


class Redis:
    """A client that speaks the protocol of Redis. A reply becomes a short text."""

    def __init__(self, port):
        self.socket = socket.create_connection((HERE, port), 60)
        self.replies = self.socket.makefile("rb")

    @staticmethod
    def request(*parts):
        return f"*{len(parts)}\r\n".encode() + b"".join(b"$%d\r\n%s\r\n" % (len(p), p) for p in (part.encode() for part in parts))

    def ask(self, command):
        self.socket.sendall(self.request(*command.split(" ")))
        return self.reply()

    def reply(self):
        kind, rest = (first := self.replies.readline().decode().removesuffix("\r\n"))[:1], first[1:]
        match kind:
            case "":
                raise AssertionError("the server closed the connection")
            case "$" if rest == "-1":
                return "nil"
            case "$":
                return self.replies.read(int(rest) + 2)[:-2].decode()
            case "*":
                return "[" + ",".join(self.reply() for _ in range(int(rest))) + "]"
            case "-":
                return "error " + rest.split(" ")[0]
            case _:
                return rest

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.replies.close()
        self.socket.close()


class KeyValueTest(unittest.TestCase):
    def asking(self, port, pairs):
        with Redis(port) as client:
            for command, expected in pairs:
                self.assertEqual(client.ask(command), expected, command)

    def test_answers_like_redis_and_keeps_its_data_when_it_is_killed(self):
        with directory() as where:
            app, log = build(f"{EXAMPLES}/key-value-server/src/Main.taut", where, "plain"), os.path.join(where, "values.log")
            with running([app, log, "0"]) as server:
                port = int(server.line().split(" ")[-1])
                self.asking(port, [
                    ("PING", "PONG"), ("SET name 値", "OK"), ("GET name", "値"), ("GET none", "nil"), ("SET name x NX", "nil"), ("SET none x XX", "nil"),
                    ("INCR n", "1"), ("INCRBY n 41", "42"), ("DECR n", "41"), ("INCR name", "error ERR"), ("SET n 07", "OK"), ("INCR n", "error ERR"),
                    ("APPEND text ab", "2"), ("APPEND text cd", "4"), ("GET text", "abcd"), ("EXISTS text name none text", "3"),
                    ("HSET h a 1 b 2", "2"), ("HSET h b 3 c 4", "1"), ("HGET h b", "3"), ("HGETALL h", "[a,1,b,3,c,4]"), ("HSET h a", "error ERR"),
                    ("RPUSH l 1 2 3", "3"), ("LPUSH l 0 z", "5"), ("LRANGE l 0 -1", "[z,0,1,2,3]"), ("LRANGE l -2 9", "[2,3]"), ("RPOP l", "3"), ("LPOP l", "z"),
                    ("LLEN l", "3"), ("GET l", "error WRONGTYPE"), ("LPUSH name 1", "error WRONGTYPE"), ("MSET p 1 q 2", "OK"), ("MGET p none q l", "[1,nil,2,nil]"),
                    ("DEL p q none", "2"), ("SET soon x PX 30", "OK"), ("SET later x EX 9000", "OK"), ("TTL name", "-1"), ("TTL none", "-2"),
                    ("what now", "error ERR")])
                with Redis(port) as client:
                    self.assertIn(int(client.ask("TTL later")), range(8900, 9001))
                time.sleep(0.05)
                self.asking(port, [("GET soon", "nil"), ("RPUSH soon y", "1"), ("TTL soon", "-1")])

                # Many commands in one packet, and one command in many. A large value needs several reads and writes.
                with Redis(port) as one, Redis(port) as two:
                    large = "0123456789" * 300000
                    slow = Redis.request("SET", "large", large)
                    one.socket.sendall(slow[:20])
                    two.socket.sendall(Redis.request("INCR", "count") * 1000)
                    self.assertEqual([two.reply() for _ in range(1000)], [str(i) for i in range(1, 1001)])
                    one.socket.sendall(slow[20:])
                    self.assertEqual(one.reply(), "OK")
                    self.assertTrue(two.ask("GET large") == large)
                    two.socket.sendall(b"*1\r\n+3\r\n")
                    self.assertEqual(two.reply(), "error ERR")
                    self.assertEqual(two.replies.read(), b"")
                    self.assertEqual(one.ask("DBSIZE"), "9")

            # The program was killed. What it had confirmed is still there, and half a command at the end does no harm.
            with open(log, "ab") as f:
                f.write(Redis.request("SET", "half", "value")[:-9])
            size = os.path.getsize(log)
            with running([app, log, "0"]) as server:
                port = int(server.line().split(" ")[-1])
                self.assertLess(os.path.getsize(log), size)
                self.asking(port, [
                    ("GET name", "値"), ("GET text", "abcd"), ("HGETALL h", "[a,1,b,3,c,4]"), ("LRANGE l 0 -1", "[0,1,2]"), ("LRANGE soon 0 -1", "[y]"),
                    ("GET count", "1000"), ("GET half", "nil"), ("DBSIZE", "9"), ("FLUSHALL", "OK"), ("DBSIZE", "0")])


@unittest.skipUnless(LINUX, "SQLite is there on Linux")
class SqliteTest(unittest.TestCase):
    def test_site_watch(self):
        """A site that fails, a receiver of notices and a database in a file."""
        state = {"site": 200, "notices": 200}
        notices = []
        meeting = threading.Barrier(3, timeout=60)

        def answer(request):
            match request.path:
                case "/site":
                    return state["site"], {}, b"welcome"
                case "/meet":
                    meeting.wait()
                    return 200, {}, b""
                case _:
                    if state["notices"] == 200:
                        notices.append((request.body, request.headers["X-Signature"]))
                    return state["notices"], {}, b""

        with directory() as where, http_server(answer) as port:
            app, settings, base = build(f"{EXAMPLES}/site-watch/src/Main.taut", where), os.path.join(where, "settings.json"), f"http://{HERE}:{port}"

            def write(value):
                with open(settings, "w") as f:
                    json.dump(value, f)

            def run(word):
                exit, out, err = finish([app, settings, word], env={"SITE_WATCH_SECRET": "key"})
                return exit, re.sub(r"\d+ ms", "N ms", out + err).splitlines()

            write({"database": os.path.join(where, "watch.db"), "every": "1s", "failures": 2, "webhook": f"{base}/notices", "sites": [
                {"name": "good", "url": f"{base}/site", "contains": "come"}, {"name": "text", "url": f"{base}/site", "contains": "bye"}]})
            good, bad = ["good: good, N ms", "text: the text is missing"], ["good: status 500", "text: status 500", "the notice could not be sent and waits for the next round"]
            self.assertEqual(run("once"), (0, good))
            state.update(site=500, notices=503)
            # Each program starts with what the one before stored.
            self.assertEqual(run("once"), (0, bad))
            self.assertEqual(run("once"), (0, bad))
            state.update(site=200, notices=200)
            self.assertEqual(run("once"), (0, good))
            self.assertEqual([re.sub(rb'"at":"[^"]*Z"', b"AT", body) for body, _ in notices], [
                b'{"site":"text","state":"down",AT,"detail":"status 500"}', b'{"site":"good","state":"down",AT,"detail":"status 500"}', b'{"site":"good","state":"up",AT,"detail":""}'])
            for body, signature in notices:
                self.assertEqual(signature, "sha256=" + hmac.new(b"key", body, hashlib.sha256).hexdigest())
            self.assertEqual(run("report"), (0, ["The last 24 hours", "good: 50.00% of 4 checks good, N ms on average, now up", "text: 0.00% of 4 checks good, N ms on average, now down"]))

            with running([app, settings, "watch"], env={"SITE_WATCH_SECRET": "key"}) as watch:
                begin = time.monotonic()
                rounds = [watch.line().split(",")[0] for _ in range(6)]
                seconds = time.monotonic() - begin
            self.assertEqual(rounds, ["good: good", "text: the text is missing"] * 3)
            self.assertTrue(1 < seconds < 60, seconds)
            self.assertEqual(len(notices), 3)

            # Each of the three sites answers only when the requests to the others are there too.
            write({"database": os.path.join(where, "other.db"), "sites": [{"name": n, "url": f"{base}/meet"} for n in "abc"]})
            self.assertEqual(run("once"), (0, ["a: good, N ms", "b: good, N ms", "c: good, N ms"]))
            write({"database": "w.db", "evry": "1s", "sites": []})
            self.assertEqual(run("once"), (1, [f"{settings}: /evry: unknown field"]))

    def test_private_tasks(self):
        """Users stay apart, also after a restart and with https."""
        with directory() as where:
            app, database = build(f"{EXAMPLES}/private-tasks/src/Main.taut", where), os.path.join(where, "tasks.db")

            def serving(talk, *arguments, context=None):
                with running([app, database, "0", *arguments]) as server:
                    port = urllib.parse.urlsplit(server.line()).port

                    def send(path, cookie="", form=""):
                        return ask(port, "POST" if form else "GET", f"/{path}", form or None, {**({"Cookie": cookie} if cookie else {}), **(FORM if form else {})}, context)
                    talk(send)

            def cookie(answer):
                self.assertEqual(answer[0], 303, answer[2])
                return answer[1]["Set-Cookie"]

            users = {}

            def first(send):
                made = cookie(send("register", form="name=Ann&password=correct+horse"))
                self.assertRegex(made, r"^session=[A-Za-z0-9_-]{43}; Path=/; Max-Age=604800; HttpOnly; SameSite=Lax$")
                ann = users["ann"] = made.split(";")[0]
                bob = cookie(send("register", form="name=Bob&password=battery+staple")).split(";")[0]
                self.assertNotEqual(ann, bob)
                self.assertEqual(send("tasks", ann, "text=caf%C3%A9+%26+%3Cb%3E")[0], 303)
                self.assertEqual(send("tasks/delete", bob, "task=1")[0], 404)
                self.assertIn("<span>café &amp; &lt;b&gt;</span>", send("", ann)[2])
                self.assertNotIn("café", send("", bob)[2])
                self.assertEqual(send("sign-in", form="name=Ann&password=battery+staple")[0], 401)
                # Other pages do not wait for passwords.
                with ThreadPoolExecutor(3) as pool:
                    checks = [pool.submit(send, "sign-in", "", "name=Ann&password=battery+staple") for _ in range(3)]
                    self.assertEqual(send("")[0], 200)
                    self.assertFalse(all(c.done() for c in checks))
                    self.assertEqual([c.result()[0] for c in checks], [401] * 3)

            def second(send):
                ann = users["ann"]
                self.assertIn("Tasks of Ann", send("", ann)[2])
                self.assertTrue(cookie(send("sign-in", form="name=ann&password=correct+horse")).endswith("; Secure"))
                self.assertIn("Max-Age=0", cookie(send("sign-out", ann, " ")))
                self.assertIn("<h2>Sign in</h2>", send("", ann)[2])

            serving(first)
            with open(database, "rb") as f:
                stored = f.read()
            self.assertIn(b"pbkdf2-sha256$600000$", stored)
            for secret in ["correct horse", users["ann"].removeprefix("session=")]:
                self.assertNotIn(secret.encode(), stored)
            certificates = Certificates(where)
            serving(second, certificates.certificate, certificates.key, context=certificates.trusting(certificates.authority))
            # Behind a proxy with https, the program itself uses http.
            serving(lambda send: self.assertTrue(cookie(send("sign-in", form="name=ann&password=correct+horse")).endswith("; Secure")), "proxy")

    @staticmethod
    def rows(size):
        return f"""done
1 [t,n,b,none,raw,f,empty,kind,size] ''; DROP TABLE account; -- é😀',-9223372036854775808,1,null,3 bytes,0.1,0 bytes,'blob',28
1 [?1 = x'00ff5c',?2 = '',typeof(?2)] 1,1,'text'
20 A number does not fit into 64 bits
21 The statement has 2 parameters, but 1 were given
21 Only one statement is allowed here
1 [1] 1
21 Only one statement is allowed here
1 [CAST(x'41ff42' AS TEXT)] 'A\ufffdB'
1 [zero] 'a\0b'
21 The text contains the character U+0000
0 [] 
1 near "SELEC": syntax error
1555 UNIQUE constraint failed: account.name
0 [] 
1 [name] 'c'
1 [] 
1 paid
275 CHECK constraint failed: money >= 0
2 [name,money] 'a',70 | 'b',30
{size} rows
1555 UNIQUE constraint failed: account.name
1 [count(*),sum(money)] {size + 2},{100 + size * (size - 1) // 2}
{size + 2} {size + 2}
0 [] 
787 FOREIGN KEY constraint failed
 closed
1 [count(*)] {size + 2}
"""

    def test_rows_in_a_file(self):
        for kind, size in [("evaluator", 100), ("checks", 20000)]:
            with directory() as where:
                command = commands(f"{PROGRAMS}/SqliteTalk.taut", where, (kind,))[kind]
                self.assertEqual(finish(command, f"{where}/data.db", size)[:2], (0, self.rows(size)), kind)
                self.assertEqual(finish(command, f"{where}/none/data.db")[:2], (0, "14 unable to open database file\n"), kind)

    def test_rows_in_a_scenario(self):
        with directory() as where:
            shutil.copy(f"{PROGRAMS}/SqliteTalk.taut", where)
            with open(f"{where}/SqliteTalk.test.json", "w") as f:
                json.dump([{"name": "talk", "args": ["data.db", "100"], "stdout": self.rows(100), "expectFiles": {},
                            "expectRows": [{"database": "data.db", "query": "SELECT count(*) FROM account", "rows": [[102]]}]}], f)
            exit, out, err = finish([TAUTIC, "test", f"{where}/SqliteTalk.taut"])
            self.assertEqual(exit, 0, out + err)


SERVERS = sorted(glob.glob("/usr/lib/postgresql/*/bin"))


@unittest.skipUnless(REQUIRED or SERVERS, "needs PostgreSQL")
class PostgresTest(unittest.TestCase):
    # The server refuses to run as root.
    USER = ["runuser", "-u", "postgres", "--"] if LINUX and os.geteuid() == 0 else []

    @classmethod
    def run_as_server(cls, *command):
        # The server keeps the outputs open, so they do not go through a pipe.
        done = subprocess.run([*cls.USER, *command], cwd="/", stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        assert done.returncode == 0, command

    @classmethod
    def control(cls, *arguments):
        cls.run_as_server(f"{SERVERS[-1]}/pg_ctl", "-D", f"{cls.where}/data", *arguments)

    @classmethod
    def options(cls, ssl="on"):
        return ["-w", "-l", f"{cls.where}/log", "-o", f"-p {cls.port} -k {cls.where} -c listen_addresses={HERE} -c ssl={ssl}"]

    @classmethod
    def setUpClass(cls):
        cls.where = subprocess.run([*cls.USER, "mktemp", "-d"], capture_output=True, text=True, check=True, cwd="/").stdout.strip()
        cls.addClassCleanup(cls.run_as_server, "rm", "-r", cls.where)
        cls.run_as_server("sh", "-c", r"""printf 's\303\251cret p\n' > "$1/pw" && "$2/initdb" -D "$1/data" -U tester -A scram-sha-256 --pwfile="$1/pw" -E UTF8 --no-locale &&
            printf 'host all open 127.0.0.1/32 trust\nhost all plain 127.0.0.1/32 password\nhost all all 127.0.0.1/32 scram-sha-256\nlocal all all trust\n' > "$1/data/pg_hba.conf" &&
            openssl req -x509 -newkey rsa:2048 -nodes -days 30 -subj /CN=localhost -addext subjectAltName=DNS:localhost -keyout "$1/data/server.key" -out "$1/data/server.crt" &&
            chmod 755 "$1" && cp "$1/data/server.crt" "$1/root.pem" && chmod 644 "$1/root.pem" """, "sh", cls.where, SERVERS[-1])
        with socket.create_server((HERE, 0)) as free:
            cls.port = free.getsockname()[1]
        cls.control(*cls.options(), "start")
        cls.addClassCleanup(cls.control, "-m", "immediate", "stop")
        for name in ["open", "plain"]:
            cls.run_as_server(f"{SERVERS[-1]}/psql", "-h", cls.where, "-p", str(cls.port), "-U", "tester", "-c", f"CREATE ROLE {name} LOGIN SUPERUSER PASSWORD 'secret'", "postgres")

    @staticmethod
    def rows(size):
        return f"""done
1 [t,n,b,none,raw,dec,day] ''; DROP TABLE account; -- é😀',-9007199254740993,yes,null,3 bytes,'1.50','2026-12-26'
1 [?column?] yes
1 [a,b,c,d] 0.1,-1.5e300,NaN,-Infinity
2 [name,money] 'a',100 | 'b',0
23505 duplicate key value violates unique constraint "account_pkey" (Key (name)=(a) already exists.)
42601 syntax error at or near "SELEC"
22021 invalid byte sequence for encoding "UTF8": 0x00
22023 The statement contains the character U+0000
08P01 bind message supplies 0 parameters, but prepared statement "" requires 1
0 [] 
0 [] 
30 rows
23514 new row for relation "account" violates check constraint "account_money_check" (Failing row contains (a, -10).)
25P02 The transaction was undone, because a statement in it had failed
2 [name,money] 'a',70 | 'b',30
{size} rows
23505 duplicate key value violates unique constraint "account_pkey" (Key (name)=(m0) already exists.)
1 [count,?column?] {size + 2},yes
{size} {size} {size},'{"é" * 40}'
{size * 100}
0 [] 
1 [a "b"] 1
 timeout
 closed
 terminating connection due to administrator command
 closed
"""

    def test_statements_passwords_and_certificates(self):
        root = f"{self.where}/root.pem"
        with directory() as where:
            run = commands(f"{PROGRAMS}/DatabaseTalk.taut", where, KINDS)

            def talk(address, *arguments, by="checks"):
                return finish(run[by], f"postgres://{address}", *arguments)[:2]

            def at(host, path="postgres"):
                return f"@{host}:{self.port}/{path}"
            tester = "tester:s%C3%A9cret%20p"
            self.assertEqual(talk(tester + at("localhost"), 20, root, by="evaluator"), (0, self.rows(20)))
            self.assertEqual(talk(tester + at(HERE, "postgres?sslmode=disable"), 20000), (0, self.rows(20000)))
            self.assertEqual(talk("tester:secret" + at(HERE)), (0, '28P01 password authentication failed for user "tester"\n'))
            self.assertEqual(talk("plain:secret" + at(HERE)), (0, " The server asks for a password without SCRAM-SHA-256, which is not safe without TLS\n"))
            self.assertEqual(talk("open" + at(HERE, "none")), (0, '3D000 database "none" does not exist\n'))
            # The certificate is for "localhost" and comes from no known authority.
            self.assertEqual(talk("open" + at("localhost", "postgres?sslmode=require")), (0, " untrusted\n"))
            self.assertEqual(talk("open" + at(HERE), 10, root), (0, " untrusted\n"))
            self.assertEqual(talk(tester + at("localhost"), 20000, root), (0, self.rows(20000)))
            self.assertEqual(talk("plain:secret" + at("localhost"), 10, root), (0, self.rows(10)))
            self.assertEqual(talk("plain:wrong" + at("localhost"), 10, root), (0, '28P01 password authentication failed for user "plain"\n'))
            self.control(*self.options("off"), "restart")
            self.assertEqual(talk("open" + at("localhost", "postgres?sslmode=verify-full")), (0, " The server does not support TLS\n"))
            self.control(*self.options(), "restart")


class ChildTest(unittest.TestCase):
    def test_other_programs(self):
        child = os.path.join(ROOT, "tests", "child.py")
        for kind, doublings in [("evaluator", 6), ("checks", 17)]:
            with directory() as where:
                os.mkdir(os.path.join(where, "work"))
                command = commands(f"{PROGRAMS}/Commands.taut", where, (kind,))[kind]
                self.assertEqual(finish(command, sys.executable, child, where, doublings)[:2], (0, f"""first 0 [<a b><><q"uote><back\\><sp ace\\><\\"><$HOME %PATH% *><é> a=b ö work] 67 0
0 [text
] 5 0
0 [long] {4 << doublings} 0
0 [] 0 0
0 [long] 400000 200000
0 [not text] 3 0
7 [] 0 7
error: timeout
error: not found
error: not found
error: invalid
error: invalid
error: invalid
error: no directory
ok <>
exit 7: no luck
"""), kind)


class ForeignTest(unittest.TestCase):
    """Functions of C, called by `tautic run` and by native programs."""
    VARIABLE = "PATH" if WINDOWS else "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
    LIBRARY = "tauttest.dll" if WINDOWS else "libtauttest.dylib" if sys.platform == "darwin" else "libtauttest.so"

    @classmethod
    def setUpClass(cls):
        place = directory()
        cls.where = place.__enter__()
        cls.addClassCleanup(place.__exit__, None, None, None)
        subprocess.run(["clang", "-shared", "-D_CRT_SECURE_NO_WARNINGS", *([] if WINDOWS else ["-fPIC"]), f"{PROGRAMS}/foreign/tauttest.c", "-o", cls.LIBRARY], cwd=cls.where, check=True)

    def everywhere(self, file):
        """What a program prints and the errors that it writes, for each way to run it."""
        env = {self.VARIABLE: os.pathsep.join([self.where, *filter(None, [ENV.get(self.VARIABLE)])])}
        for command in [[TAUTIC, "run", file], [build(file, self.where, libraries=self.where)]]:
            exit, out, err = finish(command, env=env)
            self.assertEqual(exit, 0, out + err)
            yield out, err

    def test_values_cross_the_border(self):
        with open(f"{PROGRAMS}/foreign/Foreigners.out", encoding="utf-8") as f:
            expected = f.read()
        for out, err in self.everywhere(f"{PROGRAMS}/foreign/Foreigners.taut"):
            self.assertEqual(out, expected)
            # What the program leaves open is closed at the end, the newest first.
            self.assertEqual(err, "+first +later -later -first -a ")

    def test_one_thread_at_a_time_uses_a_pointer(self):
        self.assertEqual([out for out, _ in self.everywhere(f"{PROGRAMS}/foreign/Crowd.taut")], ["0 0 0 0\n"] * 2)

    @unittest.skipUnless(LINUX, "SQLite is there on Linux")
    def test_notes_in_sqlite(self):
        self.assertEqual([out for out, _ in self.everywhere(f"{EXAMPLES}/SqliteNotes.taut")], ["1: Buy milk\n2: It's 'quoted'; drop table note\n3: \u2615\nclosed\n"] * 2)

    def test_what_is_missing(self):
        with directory() as where:
            file = os.path.join(where, "Gone.taut")
            with open(file, "w") as f:
                f.write("""object Gone {
  import Prelude.*
  import Result.*
  import AppIO.*
  import CTypes.*
  import Foreign.*
  foreign "surely_not_there" def nothing(): Unit
  foreign "c" def surely_not_there(): CInt
  def reason[T](own r: Result[String, T]): String = { r match { case Result.Ok(_) => "ok"  case Result.Err(e) => e } }
  def main: AppIO[Unit] = {
    do {
      val a <- callC(nothing)
      printLine(reason(a))
      val b <- callC(surely_not_there)
      printLine(reason(b))
    }
  }
}
""")
            self.assertEqual(finish([TAUTIC, "run", file])[:2], (0, "missing\nmissing\n"))
            exit, out, err = finish([TAUTIC, "compile", file, "-o", os.path.join(where, "gone")])
            self.assertNotEqual(exit, 0)
            self.assertIn("needs -lsurely_not_there", out + err)


if __name__ == "__main__":
    unittest.main()
