package tautic.backend

import com.sun.net.httpserver.HttpServer
import java.net.{InetSocketAddress, URI}
import java.nio.file.{Files, Path}
import java.security.MessageDigest
import java.util.zip.{ZipEntry, ZipOutputStream}
import munit.FunSuite
import scala.jdk.CollectionConverters.*
import scala.util.Using

class NativeToolchainSuite extends FunSuite {
  private val home = FunFixture[Path](_ => Files.createTempDirectory("tautic-toolchain"), dir =>
    Using.resource(Files.walk(dir))(_.sorted(java.util.Comparator.reverseOrder()).iterator.asScala.foreach(Files.delete)))

  private def archive(names: String*): Array[Byte] = {
    val bytes = new java.io.ByteArrayOutputStream
    Using.resource(new ZipOutputStream(bytes))(zip => names.foreach { name =>
      zip.putNextEntry(new ZipEntry(name))
      zip.write(name.getBytes)
      zip.closeEntry()
    })
    bytes.toByteArray
  }

  private def sha256(bytes: Array[Byte]) =
    MessageDigest.getInstance("SHA-256").digest(bytes).map(b => f"$b%02x").mkString

  private def serving[A](bytes: Array[Byte])(use: String => A): A = {
    val server = HttpServer.create(new InetSocketAddress("127.0.0.1", 0), 0)
    server.createContext("/", { exchange =>
      exchange.sendResponseHeaders(200, bytes.length)
      exchange.getResponseBody.write(bytes)
      exchange.close()
    })
    server.start()
    try use(s"http://127.0.0.1:${server.getAddress.getPort}/zig.whl") finally server.stop(0)
  }

  private def files(dir: Path) = Using.resource(Files.list(dir))(_.iterator.asScala.map(_.getFileName.toString).toList)

  home.test("a verified archive is unpacked and an installed one is kept") { dir =>
    val bytes = archive("ziglang/zig", "ziglang/zig.exe", "ziglang/lib/a.h", "ziglang-1.dist-info/METADATA")
    val good = serving(bytes)(url => NativeToolchain.install(dir, NativeToolchain.Archive(url, sha256(bytes), bytes.length), _ => ()))
    assert(good.isRight, good)
    assertEquals(files(dir), List(s"zig-${NativeToolchain.Version}"))
    assertEquals(files(good.toOption.get).sorted, List("lib", "zig", "zig.exe"))
    val command = NativeToolchain.command(dir).get
    assert(Files.isExecutable(Path.of(command.head)))
    assertEquals(command(1), "cc")
    assertEquals(NativeToolchain.install(dir, NativeToolchain.Archive("http://127.0.0.1:1/", "", 0), _ => ()), good)
  }

  home.test("a damaged, unsafe or missing archive leaves nothing behind") { dir =>
    val bytes = archive("ziglang/zig", "ziglang/../../../escaped")
    serving(bytes) { url =>
      val damaged = NativeToolchain.install(dir, NativeToolchain.Archive(url, "0" * 64, bytes.length), _ => ())
      assert(damaged.left.exists(_.contains("Checksum mismatch")), damaged)
      val unsafe = NativeToolchain.install(dir, NativeToolchain.Archive(url, sha256(bytes), bytes.length), _ => ())
      assert(unsafe.left.exists(_.contains("unsafe path")), unsafe)
    }
    assert(NativeToolchain.install(dir, NativeToolchain.Archive("http://127.0.0.1:1/", "", 0), _ => ()).isLeft)
    assertEquals(files(dir), Nil)
    assertEquals(NativeToolchain.command(dir), None)
  }

  test("the toolchain goes where the installer puts Tautic") {
    val user = Path.of("user").toAbsolutePath
    val env = Map("HOME" -> user.toString, "USERPROFILE" -> user.toString)
    assertEquals(NativeToolchain.home(env), user.resolve(".tautic").resolve("toolchain"))
    assertEquals(NativeToolchain.home(env + ("TAUTIC_HOME" -> user.resolve("t").toString)), user.resolve("t").resolve("toolchain"))
  }

  test("proxy variables are read as curl reads them") {
    val uri = URI.create("https://files.example.org/a")
    def port(env: (String, String)*) = NativeToolchain.proxy(uri, env.toMap)
      .map(_.address.asInstanceOf[InetSocketAddress].getPort)
    assertEquals(port(), None)
    assertEquals(port("HTTPS_PROXY" -> "http://localhost:3128"), Some(3128))
    assertEquals(port("https_proxy" -> "localhost:8080"), Some(8080))
    assertEquals(port("http_proxy" -> "localhost:8080"), None)
    assertEquals(port("HTTPS_PROXY" -> "http://localhost:3128", "NO_PROXY" -> "a.org, .example.org"), None)
    assertEquals(port("HTTPS_PROXY" -> "http://localhost:3128", "NO_PROXY" -> "ample.org"), Some(3128))
  }
}
