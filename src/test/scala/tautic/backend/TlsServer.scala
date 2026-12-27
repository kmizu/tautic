package tautic.backend

import java.io.{InputStream, OutputStream}
import java.net.{InetAddress, ServerSocket, Socket}
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}
import java.security.KeyStore
import java.util.Base64
import java.util.concurrent.ConcurrentLinkedQueue
import javax.net.ssl.{KeyManagerFactory, SSLContext, SSLSocket}

/** A server for Tls.taut, with a certificate for "localhost" from an authority that nobody else trusts. Another
  * certificate is between the two, and the server has to send it.
  * The first line of a connection says what the server does. */
final class TlsServer(dir: Path, protocols: Array[String]) extends AutoCloseable {
  private val store = dir.resolve("server.p12")
  private def keytool(args: String*): Unit = {
    val tool = Path.of(sys.props("java.home"), "bin", "keytool").toString
    val command = tool +: args ++: List("-keystore", store.toString, "-storetype", "PKCS12", "-storepass", "secret", "-keypass", "secret")
    val p = new ProcessBuilder(command*).redirectErrorStream(true).start()
    val log = new String(p.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
    if (p.waitFor() != 0) throw new RuntimeException(log)
  }
  if (!Files.exists(store)) {
    val key = List("-keyalg", "RSA", "-keysize", "2048", "-validity", "300")
    keytool(List("-genkeypair", "-alias", "ca", "-dname", "CN=Tautic Test Authority", "-ext", "bc:c", "-ext", "ku:c=keyCertSign") ++ key*)
    keytool(List("-genkeypair", "-alias", "middle", "-signer", "ca", "-dname", "CN=Tautic Test Office", "-ext", "bc:c", "-ext", "ku:c=keyCertSign") ++ key*)
    keytool(List("-genkeypair", "-alias", "server", "-signer", "middle", "-dname", "CN=localhost", "-ext", "san=dns:localhost",
      "-ext", "eku=serverAuth", "-ext", "ku:c=digitalSignature,keyEncipherment") ++ key*)
    keytool("-genkeypair", "-alias", "second", "-dname", "CN=localhost", "-ext", "san=dns:localhost", "-ext", "bc:c", "-ext", "eku=serverAuth",
      "-keyalg", "EC", "-groupname", "secp256r1", "-validity", "300")
  }
  private val keys = KeyStore.getInstance(store.toFile, "secret".toCharArray)

  private def pem(name: String, kind: String, items: Array[Byte]*): Path = Files.writeString(dir.resolve(name), items.map(bytes =>
    s"-----BEGIN $kind-----\n${Base64.getMimeEncoder(64, "\n".getBytes).encodeToString(bytes)}\n-----END $kind-----\n").mkString)
  /** The certificate of the authority as a PEM file. */
  val authority: Path = pem("ca.pem", "CERTIFICATE", keys.getCertificate("ca").getEncoded)
  /** For a server in Tautic: the certificate of the server and those that lead to the authority, and the key. */
  val certificate: Path = pem("server.pem", "CERTIFICATE", keys.getCertificateChain("server").map(_.getEncoded)*)
  val key: Path = pem("server.key", "PRIVATE KEY", keys.getKey("server", "secret".toCharArray).getEncoded)
  /** A key of the same kind that belongs to another certificate. */
  val otherKey: Path = pem("other.key", "PRIVATE KEY", keys.getKey("middle", "secret".toCharArray).getEncoded)
  /** Another certificate for "localhost", which is its own authority, and its key. */
  val secondCertificate: Path = pem("second.pem", "CERTIFICATE", keys.getCertificate("second").getEncoded)
  val secondKey: Path = pem("second.key", "PRIVATE KEY", keys.getKey("second", "secret".toCharArray).getEncoded)

  val context: SSLContext = {
    val only = KeyStore.getInstance("PKCS12")
    only.load(null, null)
    only.setKeyEntry("server", keys.getKey("server", "secret".toCharArray), "secret".toCharArray, keys.getCertificateChain("server"))
    val managers = KeyManagerFactory.getInstance(KeyManagerFactory.getDefaultAlgorithm)
    managers.init(only, "secret".toCharArray)
    val c = SSLContext.getInstance("TLS")
    c.init(managers.getKeyManagers, null, null)
    c
  }
  private val loopback = InetAddress.getByName("127.0.0.1")
  // A server without TLS, which answers in its own language or not at all.
  private val open = new ServerSocket(0, 50, loopback)
  // TLS is on top of a plain socket, so that the server can end the connection below it.
  private val secret = new ServerSocket()
  secret.setReceiveBufferSize(4096)
  secret.bind(new java.net.InetSocketAddress(loopback, 0))
  def port: Int = secret.getLocalPort
  def openPort: Int = open.getLocalPort

  private def line(in: InputStream): String =
    Iterator.continually(in.read()).takeWhile(c => c >= 0 && c != '\n').map(_.toChar).mkString

  private def serve(below: Socket): Unit = {
    val s = context.getSocketFactory.createSocket(below, null, below.getPort, false).asInstanceOf[SSLSocket]
    s.setUseClientMode(false)
    s.setEnabledProtocols(protocols)
    val in = s.getInputStream
    val out: OutputStream = s.getOutputStream
    line(in).split(' ').toList match {
      case List("echo") =>
        val room = new Array[Byte](1000)
        Iterator.continually(in.read(room)).takeWhile(_ >= 0).foreach(n => out.write(room, 0, n))
      // It starts late and takes everything slowly, so that the client cannot send all at once.
      case List("take", size) =>
        Thread.sleep(300)
        var left = size.toInt
        var sum = 0L
        val room = new Array[Byte](4096)
        while (left > 0) {
          val n = in.read(room, 0, left.min(4096))
          if (n < 0) left = 0 else {
            for (i <- 0 until n) sum = (sum * 31 + (room(i) & 255)) % 1000003
            left -= n
          }
        }
        out.write(s"sum $sum".getBytes)
      // The end that TLS does not announce.
      case List("drop") =>
        out.write("cut".getBytes)
        below.close()
      case other => out.write(s"unknown $other".getBytes)
    }
    s.close()
    below.close()
  }
  private def loop(server: ServerSocket)(handle: Socket => Unit): Unit = {
    val worker = new Thread(() => try while (true) {
      val s = server.accept()
      val one = new Thread(() => try handle(s) catch { case _: java.io.IOException => s.close() })
      one.setDaemon(true)
      one.start()
    } catch { case _: java.io.IOException => () })
    worker.setDaemon(true)
    worker.start()
  }
  loop(secret)(serve)
  // Java closes a socket that nobody refers to, and then the silent case would end before its time.
  private val silent = new ConcurrentLinkedQueue[Socket]()
  loop(open) { s =>
    silent.add(s)
    // The first message of TLS starts with 22. The silent case of the test sends a letter before it.
    if (s.getInputStream.read() == 22) s.getOutputStream.write("I do not know TLS\r\n".getBytes)
  }
  def close(): Unit = { open.close(); secret.close(); silent.forEach(_.close()) }
}

object TlsServer {
  /** For tests by hand: `java -cp ... tautic.backend.TlsServer DIR [PROTOCOLS]`. */
  def main(args: Array[String]): Unit = {
    val server = new TlsServer(Path.of(args(0)), args.drop(1))
    println(s"${server.port} ${server.openPort} ${server.authority}")
    Thread.sleep(Long.MaxValue)
  }
}
