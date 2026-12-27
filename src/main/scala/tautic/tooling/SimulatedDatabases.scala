package tautic.tooling

import java.lang.foreign.{Arena, FunctionDescriptor, Linker, MemorySegment, ValueLayout}
import java.lang.invoke.{MethodHandles, MethodType}
import java.math.BigInteger
import java.nio.file.{Files, Path}
import java.util.HexFormat
import scala.collection.mutable
import tautic.runtime.HostOps
import tautic.runtime.HostOps.Reply
import tautic.util.Json

/** The databases of one scenario. `Sqlite.taut` talks to the real library, but every path of the program
  * stands for a file in a directory that is gone after the scenario. */
private[tooling] final class SimulatedDatabases(files: String => Option[String], denied: Set[String]) {
  import SimulatedDatabases.*

  private var directory: Option[Path] = None
  private val places = mutable.LinkedHashMap.empty[String, Path]
  private val open = mutable.LinkedHashSet.empty[BigInteger]

  private def place(path: String): Path = {
    val dir = directory.getOrElse {
      val made = Files.createTempDirectory("tautic-test")
      directory = Some(made)
      made
    }
    // SQLite itself then finds that the file cannot be opened.
    if (denied(path)) dir.resolve("denied").resolve("x.db")
    else places.getOrElseUpdate(path, {
      val file = dir.resolve(s"${places.size}.db")
      files(path).foreach(Files.writeString(file, _))
      file
    })
  }

  /** Performs a call of `Sqlite.taut`. A program has no other C functions in a scenario. */
  def call(signature: String, args: Array[AnyRef]): Reply = signature match {
    case Open => args match {
      case Array(path: String) =>
        // These two are databases without a file, and a text with U+0000 fails before SQLite sees it.
        val real = if (path.isEmpty || path == ":memory:" || path.contains('\u0000')) path else place(path).toString
        opened(HostOps.request("CallC", signature, Array[AnyRef](real)))
      case _ => Reply.failed("unavailable")
    }
    case Close =>
      val reply = HostOps.request("CallC", signature, args)
      if (reply.failure == null) args.foreach { case n: BigInteger => open -= n; case _ => () }
      reply
    case known if Others(known) => HostOps.request("CallC", signature, args)
    case _ => Reply.failed("unavailable")
  }

  private def opened(reply: Reply): Reply = {
    if (reply.failure == null) reply.values.lift(1).foreach {
      case db: BigInteger =>
        open += db
        val guarded = HostOps.request("CallC", s"sqlite3 sqlite3_set_authorizer i32 $Db =address:${guard.address} =address:0", Array[AnyRef](db))
        if (guarded.failure != null) throw new IllegalStateException("This SQLite cannot keep a test away from other files")
      case _ => ()
    }
    reply
  }

  /** Closes what the program left open, which undoes a transaction that has not ended. */
  def closeAll(): Unit = open.toList.reverse.foreach(db => call(Close, Array[AnyRef](db)))

  def delete(): Unit = {
    closeAll()
    directory.foreach { dir =>
      val all = Files.walk(dir)
      try all.sorted(java.util.Comparator.reverseOrder()).forEach(p => Files.deleteIfExists(p)) finally all.close()
    }
    directory = None
  }

  private def values(signature: String, args: AnyRef*): List[AnyRef] = {
    val reply = call(signature, args.toArray)
    if (reply.failure == "missing") throw new IllegalStateException("The library SQLite is not installed")
    if (reply.failure != null) throw new IllegalStateException(s"SQLite failed: ${reply.failure}")
    reply.values.toList
  }

  // `Sqlite.taut` explains the first call.
  private def connect(path: String): List[AnyRef] = {
    values(Initialize)
    values(Open, path)
  }

  private def using[A](path: String)(use: (BigInteger, List[AnyRef] => Unit) => A): Either[String, A] =
    try connect(path) match {
      case code :: (db: BigInteger) :: _ =>
        def check(reply: List[AnyRef]): Unit =
          if (!Set[AnyRef](Done, Row, End)(reply.head)) throw new IllegalStateException(values(Message, db).head.toString)
        try {
          check(List(code))
          Right(use(db, check))
        } finally call(Close, Array[AnyRef](db))
      case _ => Left("Cannot open the database")
    } catch { case e: IllegalStateException => Left(e.getMessage) }

  /** Runs statements before the program starts. */
  def prepare(path: String, sql: String): Either[String, Unit] = using(path)((db, check) => check(values(Execute, db, sql)))

  /** The rows of a query. Bytes become a text such as x'00ff'. */
  def query(path: String, sql: String): Either[String, List[List[Json]]] = using(path) { (db, check) =>
    val made = values(Prepare, db, sql)
    check(made)
    made match {
      case List(_, stmt: BigInteger, tail: String) =>
        if (tail.trim.nonEmpty) throw new IllegalStateException("Only one statement is allowed here")
        def at(column: Int) = BigInteger.valueOf(column.toLong)
        val width = values(Width, stmt).head.asInstanceOf[BigInteger].intValue
        val rows = List.newBuilder[List[Json]]
        var step = values(Step, stmt)
        while (step.head == Row) {
          rows += List.tabulate(width) { column =>
            values(Kind, stmt, at(column)).head.asInstanceOf[BigInteger].intValue match {
              // An integer beyond the numbers of JSON is a text, as it would silently change.
              case 1 => values(Whole, stmt, at(column)).head.asInstanceOf[BigInteger] match {
                case n if n.abs.bitLength <= 53 => Json.Num(n.doubleValue)
                case n => Json.Str(n.toString)
              }
              case 2 => Json.Num(java.lang.Double.longBitsToDouble(values(Real, stmt, at(column)).head.asInstanceOf[BigInteger].longValue))
              case 3 => Json.Str(Option(values(Text, stmt, at(column)).head).fold("")(_.toString))
              case 4 => Json.Str(s"x'${Option(values(Blob, stmt, at(column)).head).fold("")(b => HexFormat.of.formatHex(b.asInstanceOf[Array[Byte]]))}'")
              case _ => Json.Null
            }
          }
          step = values(Step, stmt)
        }
        check(step)
        rows.result()
      case _ => throw new IllegalStateException("The query is empty")
    }
  }
}

private[tooling] object SimulatedDatabases {
  // `Foreign.scala` explains the signatures. A program that declares a function of SQLite in another way
  // does not get it, because it could reach the memory of this process.
  private val Db = "ptr:SqliteHandle:sqlite3_close"
  private val Stmt = "ptr:SqliteStatement:sqlite3_finalize"
  private val Initialize = "sqlite3 sqlite3_initialize i32"
  private val Open = s"sqlite3 sqlite3_open_v2 i32 str >?$Db =i32:6 =address:0"
  private val Close = s"sqlite3 sqlite3_close i32 own:$Db"
  private val Message = s"sqlite3 sqlite3_errmsg str $Db"
  private val Execute = s"sqlite3 sqlite3_exec i32 $Db str =address:0 =address:0 =address:0"
  private val Prepare = s"sqlite3 sqlite3_prepare_v2 i32 $Db str =i32:-1 >?$Stmt >str"
  private val Step = s"sqlite3 sqlite3_step i32 $Stmt"
  private val Width = s"sqlite3 sqlite3_column_count i32 $Stmt"
  private val Kind = s"sqlite3 sqlite3_column_type i32 $Stmt i32"
  private val Whole = s"sqlite3 sqlite3_column_int64 i64 $Stmt i32"
  private val Real = s"sqlite3 sqlite3_column_double f64 $Stmt i32"
  private val Text = s"sqlite3 sqlite3_column_text ?sized:str:i32:sqlite3_column_bytes $Stmt i32"
  private val Blob = s"sqlite3 sqlite3_column_blob ?sized:bytes:i32:sqlite3_column_bytes $Stmt i32"
  private val Others = Set(Initialize, Message, Execute, Prepare, Step, Width, Kind, Whole, Real, Text, Blob,
    s"sqlite3 sqlite3_extended_errcode i32 $Db",
    s"sqlite3 sqlite3_busy_timeout i32 $Db i32",
    s"sqlite3 sqlite3_total_changes i32 $Db",
    s"sqlite3 sqlite3_changes i32 $Db",
    s"sqlite3 sqlite3_finalize i32 own:$Stmt",
    s"sqlite3 sqlite3_reset i32 $Stmt",
    s"sqlite3 sqlite3_bind_parameter_count i32 $Stmt",
    s"sqlite3 sqlite3_bind_null i32 $Stmt i32",
    s"sqlite3 sqlite3_bind_int64 i32 $Stmt i32 i64",
    s"sqlite3 sqlite3_bind_double i32 $Stmt i32 f64",
    s"sqlite3 sqlite3_bind_text i32 $Stmt i32 sized:str:i32 =address:-1",
    s"sqlite3 sqlite3_bind_blob i32 $Stmt i32 sized:bytes:i32 =address:-1",
    s"sqlite3 sqlite3_bind_zeroblob i32 $Stmt i32 i32",
    s"sqlite3 sqlite3_column_name ?str $Stmt i32")
  /** All calls that a scenario can make. A test compares them with `Sqlite.taut`. */
  val signatures: Set[String] = Others + Open + Close

  private val Done = BigInteger.ZERO
  private val Row = BigInteger.valueOf(100)
  private val End = BigInteger.valueOf(101)

  /** SQLite asks this before it runs a statement: 0 allows an action and 1 refuses it. */
  def permit(data: MemorySegment, action: Int, first: MemorySegment, second: MemorySegment, database: MemorySegment, trigger: MemorySegment): Int = {
    def text(at: MemorySegment): Option[String] =
      Option.when(at.address != 0)(at.reinterpret(Long.MaxValue).getString(0))
    // An exception must not leave a function that C has called.
    try action match {
      // ATTACH, also as a part of VACUUM. Without a text, the name is known only later.
      case 24 => if (text(first).exists(name => name.isEmpty || name == ":memory:")) 0 else 1
      case 19 => if (text(first).exists(_.toLowerCase.endsWith("_store_directory"))) 1 else 0
      case 31 => if (text(second).exists(_.equalsIgnoreCase("load_extension"))) 1 else 0
      case _ => 0
    } catch { case _: Throwable => 1 }
  }

  private lazy val guard: MemorySegment = {
    val address = classOf[MemorySegment]
    val method = MethodHandles.lookup().bind(this, "permit",
      MethodType.methodType(classOf[Int], address, classOf[Int], address, address, address, address))
    val at = ValueLayout.ADDRESS
    Linker.nativeLinker().upcallStub(method, FunctionDescriptor.of(ValueLayout.JAVA_INT, at, ValueLayout.JAVA_INT, at, at, at, at), Arena.global())
  }
}
