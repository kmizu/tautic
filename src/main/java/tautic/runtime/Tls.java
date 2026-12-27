package tautic.runtime;

import java.io.ByteArrayInputStream;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.channels.SocketChannel;
import java.nio.charset.StandardCharsets;
import java.security.GeneralSecurityException;
import java.security.KeyFactory;
import java.security.KeyStore;
import java.security.PrivateKey;
import java.security.Signature;
import java.security.cert.Certificate;
import java.security.cert.CertificateException;
import java.security.cert.CertificateFactory;
import java.security.spec.PKCS8EncodedKeySpec;
import java.util.Arrays;
import java.util.Base64;
import javax.net.ssl.KeyManagerFactory;
import javax.net.ssl.SSLContext;
import javax.net.ssl.SSLEngine;
import javax.net.ssl.SSLEngineResult;
import javax.net.ssl.SSLEngineResult.HandshakeStatus;
import javax.net.ssl.SSLException;
import javax.net.ssl.SSLParameters;
import javax.net.ssl.TrustManagerFactory;

/** TLS on a channel that does not block. {@code tls.c} and {@code net.c} do the same for
 *  native programs, and explain {@code owed}. No method waits. */
final class Tls {
  private static final byte[] NONE = new byte[0];
  private final SocketChannel channel;
  private final SSLEngine engine;
  // Encrypted bytes that have arrived and that have to leave, and plain ones for the program. All are ready to be read.
  private ByteBuffer in = ByteBuffer.allocate(0), out = ByteBuffer.allocate(0), plain = ByteBuffer.allocate(0);
  private boolean ended;
  // Whether a server has not agreed on the keys with the client yet. A client does that before the program uses it.
  private boolean greeting;
  private Sockets.Failure broken;
  private boolean owed;
  private byte last;

  /** `roots` is a PEM text, or empty for the authorities that Java trusts. */
  Tls(SocketChannel channel, String host, String roots) throws Sockets.Failure {
    this.channel = channel;
    try {
      SSLContext context = SSLContext.getInstance("TLS");
      TrustManagerFactory trust = TrustManagerFactory.getInstance(TrustManagerFactory.getDefaultAlgorithm());
      KeyStore store = null;
      if (!roots.isEmpty()) {
        store = KeyStore.getInstance(KeyStore.getDefaultType());
        store.load(null, null);
        int count = 0;
        for (Certificate c : CertificateFactory.getInstance("X.509").generateCertificates(new ByteArrayInputStream(roots.getBytes(StandardCharsets.UTF_8))))
          store.setCertificateEntry("root" + count++, c);
        if (count == 0) throw new Sockets.Failure("invalid");
      }
      trust.init(store);
      context.init(null, trust.getTrustManagers(), null);
      engine = context.createSSLEngine(host, -1);
      engine.setUseClientMode(true);
      SSLParameters parameters = engine.getSSLParameters();
      parameters.setEndpointIdentificationAlgorithm("HTTPS");
      parameters.setProtocols(new String[] { "TLSv1.3", "TLSv1.2" });
      engine.setSSLParameters(parameters);
    } catch (CertificateException e) {
      throw new Sockets.Failure("invalid");
    } catch (GeneralSecurityException | IOException e) {
      throw new Sockets.Failure("failed");
    }
  }

  /** The side of a server. */
  Tls(SocketChannel channel, SSLContext context) {
    this.channel = channel;
    engine = context.createSSLEngine();
    engine.setUseClientMode(false);
    engine.setEnabledProtocols(new String[] { "TLSv1.3", "TLSv1.2" });
    greeting = true;
  }

  /** What a server with these certificates, its own first, and this key needs. Both are PEM texts. */
  static SSLContext server(String certificate, String key) throws Sockets.Failure {
    try {
      Certificate[] chain = CertificateFactory.getInstance("X.509")
        .generateCertificates(new ByteArrayInputStream(certificate.getBytes(StandardCharsets.UTF_8))).toArray(Certificate[]::new);
      String begin = "-----BEGIN PRIVATE KEY-----";
      int from = key.indexOf(begin), to = key.indexOf("-----END PRIVATE KEY-----");
      if (chain.length == 0 || from < 0 || to < from) throw new Sockets.Failure("invalid");
      var bytes = new PKCS8EncodedKeySpec(Base64.getMimeDecoder().decode(key.substring(from + begin.length(), to)));
      PrivateKey secret = KeyFactory.getInstance(chain[0].getPublicKey().getAlgorithm()).generatePrivate(bytes);
      check(secret, chain[0]);
      KeyStore store = KeyStore.getInstance("PKCS12");
      store.load(null, null);
      store.setKeyEntry("server", secret, new char[0], chain);
      KeyManagerFactory keys = KeyManagerFactory.getInstance(KeyManagerFactory.getDefaultAlgorithm());
      keys.init(store, new char[0]);
      SSLContext context = SSLContext.getInstance("TLS");
      context.init(keys.getKeyManagers(), null, null);
      return context;
    } catch (GeneralSecurityException | IOException | IllegalArgumentException e) {
      throw new Sockets.Failure("invalid");
    }
  }

  /** Fails if the key does not belong to the certificate. */
  private static void check(PrivateKey key, Certificate certificate) throws GeneralSecurityException {
    String algorithm = switch (key.getAlgorithm()) {
      case "RSA" -> "SHA256withRSA";
      case "EC" -> "SHA256withECDSA";
      default -> key.getAlgorithm();
    };
    Signature signature = Signature.getInstance(algorithm);
    signature.initSign(key);
    signature.update(NONE);
    byte[] signed = signature.sign();
    signature.initVerify(certificate.getPublicKey());
    signature.update(NONE);
    if (!signature.verify(signed)) throw new GeneralSecurityException("another key");
  }

  synchronized boolean greeting() { return greeting && broken == null; }
  /** What to wait for before sending more. */
  synchronized int writes() {
    return greeting && !out.hasRemaining() ? java.nio.channels.SelectionKey.OP_READ : java.nio.channels.SelectionKey.OP_WRITE;
  }

  private void fail(IOException e) {
    String reason = Sockets.reason(e);
    for (Throwable t = e; t != null; t = t.getCause()) if (t instanceof CertificateException) reason = "untrusted";
    if (broken == null) broken = new Sockets.Failure(reason);
  }
  private void check() throws Sockets.Failure { if (broken != null) throw broken; }

  private boolean flush() throws IOException {
    while (out.hasRemaining()) if (channel.write(out) == 0) return false;
    return true;
  }

  /** Encrypts bytes, or writes a message of the handshake. */
  private SSLEngineResult wrap(ByteBuffer from) throws SSLException {
    out.compact();
    while (true) {
      SSLEngineResult result = engine.wrap(from, out);
      if (result.getStatus() != SSLEngineResult.Status.BUFFER_OVERFLOW) {
        out.flip();
        return result;
      }
      out = ByteBuffer.allocate(out.position() + engine.getSession().getPacketBufferSize()).put(out.flip());
    }
  }

  /** Decrypts one record. Returns whether that was possible with what has arrived. */
  private boolean unwrap() throws SSLException {
    plain.compact();
    try {
      while (true) {
        SSLEngineResult result = engine.unwrap(in, plain);
        switch (result.getStatus()) {
          case BUFFER_OVERFLOW -> plain = ByteBuffer.allocate(plain.position() + engine.getSession().getApplicationBufferSize()).put(plain.flip());
          case BUFFER_UNDERFLOW -> { return false; }
          case CLOSED -> { ended = true; return true; }
          default -> { return true; }
        }
      }
    } finally {
      plain.flip();
    }
  }

  /** Receives encrypted bytes. Returns whether there were any. */
  private boolean fill() throws IOException {
    if (in.capacity() - in.remaining() < 32768) in = ByteBuffer.allocate(in.remaining() + 65536).put(in);
    else in.compact();
    int n;
    try { n = channel.read(in); } finally { in.flip(); }
    // An end that TLS does not announce can be the work of a third party.
    if (n < 0 && broken == null) broken = new Sockets.Failure("closed");
    return n > 0;
  }

  /** Runs what the handshake needs besides input. */
  private void answer() throws IOException {
    while (true) {
      HandshakeStatus status = engine.getHandshakeStatus();
      if (status == HandshakeStatus.NEED_TASK) for (Runnable task; (task = engine.getDelegatedTask()) != null;) task.run();
      else if (status != HandshakeStatus.NEED_WRAP || engine.isOutboundDone()) return;
      else wrap(ByteBuffer.wrap(NONE));
    }
  }

  /** Continues the handshake. Returns 0 when it is over, or the operation of a selector to wait for. */
  synchronized int handshake() throws Sockets.Failure {
    try {
      if (engine.getHandshakeStatus() == HandshakeStatus.NOT_HANDSHAKING && engine.getSession().getProtocol().equals("NONE")) engine.beginHandshake();
      while (true) {
        answer();
        if (!flush()) return java.nio.channels.SelectionKey.OP_WRITE;
        if (engine.getHandshakeStatus() == HandshakeStatus.NOT_HANDSHAKING) return 0;
        if (ended) throw new Sockets.Failure("closed");
        if (!unwrap() && !fill()) {
          check();
          return java.nio.channels.SelectionKey.OP_READ;
        }
      }
    } catch (IOException e) {
      fail(e);
      // The last bytes tell the server about the failure.
      try { answer(); flush(); } catch (IOException again) { /* The first failure counts. */ }
      throw broken;
    }
  }

  /** Whether the program has something to read: bytes, the end or a failure. */
  synchronized boolean arrived() {
    try {
      while (!plain.hasRemaining() && !ended && broken == null) {
        boolean more = unwrap();
        answer();
        // Answers to the server. If they do not leave now, they leave with the next bytes.
        flush();
        if (greeting && engine.getHandshakeStatus() == HandshakeStatus.NOT_HANDSHAKING && !engine.getSession().getProtocol().equals("NONE"))
          greeting = false;
        if (!more && !fill()) break;
      }
    } catch (IOException e) {
      fail(e);
      // The last bytes tell the client about the failure.
      if (greeting) try { answer(); flush(); } catch (IOException again) { /* The first failure counts. */ }
    }
    return plain.hasRemaining() || ended || broken != null;
  }

  /** The bytes that have arrived, none at the end, or null if there is nothing yet. */
  synchronized byte[] receive(int limit) throws Sockets.Failure {
    if (!arrived()) return null;
    if (!plain.hasRemaining() && !ended) throw broken;
    byte[] bytes = new byte[Math.min(limit, plain.remaining())];
    plain.get(bytes);
    return bytes;
  }

  /** Sends bytes from `at` and returns how many the program must not send again. */
  synchronized int send(byte[] bytes, int at) throws Sockets.Failure {
    if (greeting) arrived();
    check();
    if (greeting) return 0;
    int done = at;
    try {
      if (!flush() || at == bytes.length) return 0;
      if (owed) {
        if (bytes[at] != last) broken = new Sockets.Failure("failed");
        check();
        owed = false;
        done++;
      }
      while (done < bytes.length) {
        SSLEngineResult result = wrap(ByteBuffer.wrap(bytes, done, Math.min(bytes.length - done, 16384)));
        if (result.getStatus() == SSLEngineResult.Status.CLOSED) throw new java.nio.channels.ClosedChannelException();
        done += result.bytesConsumed();
        answer();
        if (!flush()) {
          if (done > at) {
            owed = true;
            last = bytes[--done];
          }
          break;
        }
      }
    } catch (IOException e) {
      fail(e);
      throw broken;
    }
    return done - at;
  }

  /** Tells the server that the connection ends. Unread bytes would make the system reset the connection. */
  synchronized void goodbye() {
    try {
      if (broken == null && !out.hasRemaining()) {
        engine.closeOutbound();
        answer();
        flush();
      }
      for (int i = 0; i < 16 && broken == null; i++) {
        in.position(in.limit());
        if (!fill()) break;
      }
    } catch (IOException e) { /* The connection ends in any case. */ }
  }
}
