"""The other side of programs that use the network."""
import contextlib, http.client, os, socket, ssl, subprocess, threading, time

from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HERE = "127.0.0.1"
CONFIG = """[req]
distinguished_name = name
[name]
[authority]
basicConstraints = critical, CA:TRUE
keyUsage = critical, keyCertSign
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid
[server]
subjectAltName = DNS:localhost
extendedKeyUsage = serverAuth
keyUsage = critical, digitalSignature, keyEncipherment
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid
[second]
basicConstraints = critical, CA:TRUE
subjectAltName = DNS:localhost
extendedKeyUsage = serverAuth
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid
"""


class Certificates:
    """A certificate for "localhost" from an authority that nobody else trusts. Another certificate is between the two, and
    the server has to send it. `second` is its own authority."""

    def __init__(self, where):
        self.where = where
        with open(self.path("openssl.cnf"), "w") as f:
            f.write(CONFIG)
        for name in ["ca", "middle", "server"]:
            self.openssl("genpkey", "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:2048", "-out", f"{name}.key")
        self.openssl("genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256", "-pkeyopt", "ec_param_enc:named_curve", "-out", "second.key")
        self.alone("ca", "Tautic Test Authority", "authority")
        self.alone("second", "localhost", "second")
        self.signed("middle", "Tautic Test Office", "authority", "ca")
        self.signed("server", "localhost", "server", "middle")
        with open(self.path("server.pem"), "a") as chain, open(self.path("middle.pem")) as middle:
            chain.write(middle.read())
        self.authority, self.certificate, self.key = self.path("ca.pem"), self.path("server.pem"), self.path("server.key")
        # A key of the same kind that belongs to another certificate.
        self.other_key = self.path("middle.key")
        self.second_certificate, self.second_key = self.path("second.pem"), self.path("second.key")

    def path(self, name):
        return os.path.join(self.where, name)

    def openssl(self, *arguments):
        done = subprocess.run(["openssl", *arguments], cwd=self.where, capture_output=True, env={**os.environ, "OPENSSL_CONF": self.path("openssl.cnf")})
        assert done.returncode == 0, done.stderr.decode()

    # Apple refuses certificates that are valid for more than 825 days.
    def alone(self, name, subject, kind):
        self.openssl("req", "-x509", "-new", "-key", f"{name}.key", "-subj", f"/CN={subject}", "-days", "300", "-config", "openssl.cnf", "-extensions", kind, "-sha256", "-out", f"{name}.pem")

    def signed(self, name, subject, kind, signer):
        self.openssl("req", "-new", "-key", f"{name}.key", "-subj", f"/CN={subject}", "-config", "openssl.cnf", "-out", f"{name}.csr")
        self.openssl("x509", "-req", "-in", f"{name}.csr", "-CA", f"{signer}.pem", "-CAkey", f"{signer}.key", "-CAcreateserial", "-days", "300", "-sha256",
                     "-extfile", "openssl.cnf", "-extensions", kind, "-out", f"{name}.pem")

    def serving(self, *versions):
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(self.certificate, self.key)
        if versions:
            context.minimum_version, context.maximum_version = min(versions), max(versions)
        return context

    def trusting(self, authority):
        return ssl.create_default_context(cafile=authority)


def line(stream):
    """A line of a stream or socket without its end."""
    out = b""
    while (byte := stream.recv(1)) and byte != b"\n":
        out += byte
    return out.decode()


@contextlib.contextmanager
def accepting(handle, size=None):
    """Calls `handle` in a thread of its own for each connection. Gives the port."""
    listener = socket.socket()
    if size:
        listener.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, size)
    listener.bind((HERE, 0))
    listener.listen(50)
    open_sockets = []

    def one(connection, number):
        with contextlib.suppress(OSError):
            handle(connection, number)

    def loop():
        number = 0
        with contextlib.suppress(OSError):
            while True:
                connection, _ = listener.accept()
                number += 1
                open_sockets.append(connection)
                threading.Thread(target=one, args=(connection, number), daemon=True).start()

    threading.Thread(target=loop, daemon=True).start()
    try:
        yield listener.getsockname()[1]
    finally:
        with contextlib.suppress(OSError):
            listener.shutdown(socket.SHUT_RDWR)
        listener.close()
        for s in open_sockets:
            s.close()


@contextlib.contextmanager
def tls_server(certificates, *versions):
    """A server for Tls.taut. The first line of a connection says what it does. Gives its port and that of a server without TLS."""
    context = certificates.serving(*versions)

    def secret(below, _):
        s = context.wrap_socket(below, server_side=True)
        match line(s).split(" "):
            case ["echo"]:
                while data := s.recv(1000):
                    s.sendall(data)
            case ["take", size]:
                # It starts late and takes everything slowly, so that the client cannot send all at once.
                time.sleep(0.3)
                left, total = int(size), 0
                while left > 0 and (data := s.recv(min(left, 4096))):
                    for byte in data:
                        total = (total * 31 + byte) % 1000003
                    left -= len(data)
                s.sendall(f"sum {total}".encode())
            case ["drop"]:
                # The end that TLS does not announce.
                s.sendall(b"cut")
                s.close()
                return
            case other:
                s.sendall(f"unknown {other}".encode())
        s.settimeout(10)
        with contextlib.suppress(OSError):
            s.unwrap()
        s.close()

    def plain(s, _):
        # The first message of TLS starts with 22. The silent case of the test sends a letter before it.
        if s.recv(1) == b"\x16":
            s.sendall(b"I do not know TLS\r\n")

    with accepting(secret, 4096) as port, accepting(plain) as open_port:
        yield port, open_port


@contextlib.contextmanager
def http_server(answer, context=None):
    """`answer` gets a request with `command`, `path`, `headers` and `body`, and gives status, headers and bytes. An answer in
    chunks has `None` in place of the headers."""

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def handle_one_request(self):
            with contextlib.suppress(ConnectionError):
                super().handle_one_request()

        def reply(self):
            self.body = self.rfile.read(int(self.headers.get("Content-Length", 0)))
            status, headers, data = answer(self)
            self.send_response(status)
            for name, value in (headers or {}).items():
                self.send_header(name, value)
            if headers is None:
                self.send_header("Transfer-Encoding", "chunked")
                parts = [data[i:i + 5000] for i in range(0, len(data), 5000)] + [b""]
                data = b"".join(b"%x\r\n%s\r\n" % (len(p), p) for p in parts)
            else:
                self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        do_GET = do_POST = do_HEAD = do_PUT = reply

        def log_message(self, *_):
            pass

    class Server(ThreadingHTTPServer):
        daemon_threads = True
        request_queue_size = 50

        def finish_request(self, request, address):
            # A failed handshake ends only its own connection.
            with contextlib.suppress(OSError):
                if not context:
                    return super().finish_request(request, address)
                with context.wrap_socket(request, server_side=True) as secret:
                    super().finish_request(secret, address)

        def shutdown_request(self, request):
            with contextlib.suppress(OSError):
                super().shutdown_request(request)

    server = Server((HERE, 0), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    try:
        yield server.server_address[1]
    finally:
        server.shutdown()
        server.server_close()


def ask(port, method, path, body=None, headers={}, context=None):
    """Sends a request on a new connection. Gives status, headers and text."""
    c = http.client.HTTPSConnection("localhost", port, timeout=60, context=context) if context else http.client.HTTPConnection(HERE, port, timeout=60)
    try:
        c.request(method, path, body.encode() if isinstance(body, str) else body, headers)
        r = c.getresponse()
        return r.status, r.headers, r.read().decode()
    finally:
        c.close()


def raw(port, *parts, context=None):
    """Sends text on a new connection and returns everything until the server closes it."""
    s = socket.create_connection((HERE, port), 30)
    with context.wrap_socket(s, server_hostname="localhost") if context else s as s:
        for part in parts:
            s.sendall(part.encode())
            time.sleep(0.02)
        out = b""
        while data := s.recv(65536):
            out += data
        return out.decode()
