package tautic.backend

import java.io.{IOException, OutputStream}
import java.net.{InetSocketAddress, Proxy, URI}
import java.nio.file.{Files, Path, Paths, StandardCopyOption}
import java.security.{DigestOutputStream, MessageDigest}
import java.util.zip.ZipFile
import scala.jdk.CollectionConverters.*
import scala.util.Using

/** An optional C compiler and LLVM backend that Tautic downloads for itself.
  *
  * Zig ships clang together with the C libraries of every supported system, so that no SDK,
  * Visual Studio or package manager is needed. The archives are the official wheels on PyPI. */
object NativeToolchain {
  val Version = "0.17.1"

  private[backend] final case class Archive(url: String, sha256: String, bytes: Long)

  private def wheel(path: String, platform: String, sha256: String, bytes: Long): Archive =
    Archive(s"https://files.pythonhosted.org/packages/$path/ziglang-$Version-py3-none-$platform.whl", sha256, bytes)

  private val archives = Map(
    "linux-x64" -> wheel("59/e3/2a34676370a11c36b7cd04ffb2439c1089c0530cf4b01408c77cf7f8d9c3",
      "manylinux_2_12_x86_64.manylinux2010_x86_64.musllinux_1_1_x86_64",
      "ea6cc5d87b033cf0aedfbc8f9549a908cae6c50ac31f1698188fa48a74524b54", 101083562L),
    "linux-arm64" -> wheel("91/72/bb7c4f098ba3e535fa2ebefd9f26327ba63fb0672562959255cb5dd37aff",
      "manylinux_2_17_aarch64.manylinux2014_aarch64.musllinux_1_1_aarch64",
      "b7c5f02fccd40f89b999ee16a1f5ddced56e6182370f8affe494bcf8a28cf07e", 98063064L),
    "macos-x64" -> wheel("17/f6/f4dfc8cf0e510980fda251a8edf99823b9446f5d7a2a6a24801e55e09c28",
      "macosx_13_0_x86_64", "4e0b4b9c02b8d0d220e9948010f860b62ff11d96abb39762eca5fa2ef3f7bc97", 104485232L),
    "macos-arm64" -> wheel("ea/e1/4a9a97324fcf2d292c14a2e0121ea0df86c01d0c307ea24fa35aebaccd15",
      "macosx_13_0_arm64", "09953b6af7f64168b915180a42774f520f92d86ef6331b28e33915c7e1f0bb23", 100390379L),
    "windows-x64" -> wheel("c8/6c/2013114fa780f0cf490cdc98bdd5bf7dce706a5dbd86e50ec4132cf7d4b1",
      "win_amd64", "69c3dfc3aff6a297ec4017aa904782c0e450eb988982d7f675d83edce27526fb", 101924940L)
  )

  private lazy val windows = sys.props.getOrElse("os.name", "").toLowerCase.contains("win") && !mac
  private lazy val mac = sys.props.getOrElse("os.name", "").toLowerCase.contains("mac")

  private[backend] def platform: String = {
    val system = if (windows) "windows" else if (mac) "macos" else sys.props.getOrElse("os.name", "").toLowerCase
    val machine = sys.props.getOrElse("os.arch", "") match {
      case "amd64" | "x86_64"  => "x64"
      case "aarch64" | "arm64" => "arm64"
      case other               => other
    }
    s"$system-$machine"
  }

  /** `~/.tautic/toolchain`, next to the versions that the installer manages. */
  def home: Path = home(sys.env)

  // The installer reads the same variables. `user.home` can differ from HOME.
  private[backend] def home(env: Map[String, String]): Path = {
    def setting(name: String) = env.get(name).filter(_.nonEmpty).map(Paths.get(_))
    setting("TAUTIC_HOME").getOrElse(
      setting(if (windows) "USERPROFILE" else "HOME").getOrElse(Paths.get(sys.props("user.home"))).resolve(".tautic")
    ).resolve("toolchain").toAbsolutePath
  }

  /** The compiler command, when the toolchain is installed. */
  def command: Option[List[String]] = command(home)

  private[backend] def command(home: Path): Option[List[String]] = {
    val zig = directory(home).resolve(if (windows) "zig.exe" else "zig")
    // Programs must also run on machines other than the one that built them, and must not
    // depend on whether Visual Studio is installed.
    Option.when(Files.isRegularFile(zig))(List(zig.toString, "cc", "-mcpu=baseline") ++
      (if (windows) List("-target", "x86_64-windows-gnu") else Nil))
  }

  private def directory(home: Path): Path = home.resolve(s"zig-$Version")

  def install(log: String => Unit): Either[String, Path] = archives.get(platform) match {
    case None => Left(s"No toolchain is available for $platform. Install clang 15 or later instead.")
    case Some(archive) => install(home, archive, log)
  }

  private[backend] def install(home: Path, archive: Archive, log: String => Unit): Either[String, Path] = {
    val target = directory(home)
    if (command(home).isDefined) Right(target)
    else try {
      Files.createDirectories(home)
      // Unpacked next to the final place, so that an interrupted run never looks complete.
      val work = Files.createTempDirectory(home, "download-")
      try {
        log(s"Downloading zig $Version (${archive.bytes / 1000000} MB) from ${URI.create(archive.url).getHost}")
        val file = work.resolve("zig.zip")
        val actual = download(archive.url, file)
        if (actual != archive.sha256) Left(s"Checksum mismatch for ${archive.url}: expected ${archive.sha256}, got $actual")
        else {
          log(s"Unpacking to $target")
          val unpacked = work.resolve("unpacked")
          unpack(file, unpacked)
          if (Files.exists(target)) delete(target)
          Files.move(unpacked, target, StandardCopyOption.ATOMIC_MOVE)
          Right(target)
        }
      } finally delete(work)
    } catch { case e: IOException => Left(s"Cannot install the toolchain: $e") }
  }

  /** Deletes the toolchain. Returns false when there was none. */
  def remove(): Boolean = {
    val found = Files.isDirectory(home)
    if (found) delete(home)
    found
  }

  private def download(url: String, file: Path): String = {
    val uri = URI.create(url)
    val connection = proxy(uri, sys.env).fold(uri.toURL.openConnection())(uri.toURL.openConnection(_))
    connection.setConnectTimeout(30000)
    connection.setReadTimeout(60000)
    val digest = MessageDigest.getInstance("SHA-256")
    Using.resources(connection.getInputStream, new DigestOutputStream(Files.newOutputStream(file), digest)) {
      (in, out) => in.transferTo(out: OutputStream)
    }
    digest.digest().map(b => f"$b%02x").mkString
  }

  /** The proxy that curl would use. Java itself ignores these variables. */
  private[backend] def proxy(uri: URI, env: Map[String, String]): Option[Proxy] = {
    def setting(name: String) = env.get(name.toLowerCase).orElse(env.get(name.toUpperCase)).filter(_.nonEmpty)
    val direct = setting("no_proxy").toList.flatMap(_.split(",")).map(_.trim.stripPrefix("*").stripPrefix("."))
      .exists(d => d.nonEmpty && (uri.getHost == d || uri.getHost.endsWith("." + d)))
    if (direct) None
    else setting(s"${uri.getScheme}_proxy").flatMap { value =>
      val address = URI.create(if (value.contains("://")) value else s"http://$value")
      Option(address.getHost).map(h =>
        new Proxy(Proxy.Type.HTTP, new InetSocketAddress(h, if (address.getPort < 0) 80 else address.getPort)))
    }
  }

  private def unpack(file: Path, target: Path): Unit = {
    val prefix = "ziglang/"
    Using.resource(new ZipFile(file.toFile)) { zip =>
      zip.entries().asScala.filter(e => !e.isDirectory && e.getName.startsWith(prefix)).foreach { entry =>
        val path = target.resolve(entry.getName.stripPrefix(prefix)).normalize()
        if (!path.startsWith(target)) throw new IOException(s"unsafe path in archive: ${entry.getName}")
        Files.createDirectories(path.getParent)
        Using.resource(zip.getInputStream(entry))(Files.copy(_, path))
      }
    }
    val zig = target.resolve("zig")
    if (Files.exists(zig) && !zig.toFile.setExecutable(true, false)) throw new IOException(s"cannot make $zig executable")
  }

  private def delete(path: Path): Unit = if (Files.exists(path))
    Using.resource(Files.walk(path))(_.sorted(java.util.Comparator.reverseOrder()).iterator.asScala.foreach(Files.delete))
}
