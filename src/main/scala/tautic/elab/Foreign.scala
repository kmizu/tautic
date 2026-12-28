package tautic.elab

import scala.util.boundary
import scala.util.boundary.break
import tautic.kernel.*
import tautic.syntax.*
import tautic.syntax.SurfaceExpr.*
import tautic.util.{Diagnostic, Span}

/**
 * Gives `foreign` declarations their meaning. A function becomes an ordinary definition that describes
 * the call with the values of `stdlib/CTypes.taut`, so the kernel learns nothing new about C.
 *
 * The first argument of `HostOp.CallC` tells the runtime how to call: the library, the C name, the type
 * of the result and those of the parameters, separated by spaces.
 *  - `i32 u32 i64 u64 long ulong size f64 str`, and `void` for a result
 *  - `sized:str:N` and `sized:bytes:N` for an address and a length. A result has `:f` with the function for the length
 *  - `ptr:T:f` for a pointer of the type `T` that `f` closes, `-` if nothing does
 *  - `=t:n` for a constant, `>t` for an `out` parameter, `room:N` for memory to fill
 *  - `own:` before a `ptr` that C closes, and `?` before what may be NULL
 */
private[tautic] object Foreign {
  private def annotation(all: List[SurfaceAnnotation]): Option[SurfaceAnnotation] = all.find(_.name == "foreign")
  def declared(d: TopDecl): Boolean = d match {
    case f: TopDecl.DefDecl => annotation(f.annotations).nonEmpty
    case c: TopDecl.CaseClassDecl => annotation(c.annotations).nonEmpty
    case _ => false
  }

  private def error(why: String, at: Span): Diagnostic = Diagnostic(Diagnostic.Severity.Error, "E100", why, at)
  private val MostParams = 30
  private def isName(s: String): Boolean = s.nonEmpty && !s.head.isDigit && s.forall(c => c < 128 && (c.isLetterOrDigit || c == '_'))
  private def isLibrary(s: String): Boolean = s.nonEmpty && s.head != '-' && s.forall(c => c < 128 && (c.isLetterOrDigit || "_-+.".contains(c)))

  private def closerOf(tpe: String): String = s"${tpe}_closer"

  /** The definition that remembers how to close the pointers of a type. */
  def closer(decl: TopDecl.CaseClassDecl): Either[Diagnostic, TopDecl.DefDecl] = {
    val a = annotation(decl.annotations).get
    val name = a.args.drop(1).collectFirst { case StrLitExpr(s, _) => s }.getOrElse("-")
    a.args.head match {
      case StrLitExpr(lib, at) if !isLibrary(lib) => Left(error(s"'$lib' is not the name of a library. Write \"z\" for libz", at))
      case StrLitExpr(lib, _) => Right(new TopDecl.DefDecl(Nil, closerOf(decl.name), Nil, Nil, Some(VarExpr("String", a.span)),
        StrLitExpr(s"$lib $name", a.span), isProperty = false, span = decl.span))
      case other => Left(error("Expected the name of a library", other.span))
    }
  }

  /** How a value crosses the border. `tpe` is its type in the program. */
  private enum Kind {
    case Whole(code: String)
    case Real
    case Text
    case Sized(bytes: Boolean, length: String)
    case Pointer(name: String, closer: String)
    case Room(length: String)
    case Address
  }

  def expand(env: ElabEnv, decl: TopDecl.DefDecl): Either[Diagnostic, TopDecl.DefDecl] = boundary {
    def reject(why: String, at: Span): Nothing = break(Left(error(why, at)))
    val note = annotation(decl.annotations).get
    val at = note.span
    def name(n: String): SurfaceExpr = VarExpr(n, at)
    def member(owner: String, n: String): SurfaceExpr = SelectExpr(name(owner), n, at)
    def generic(n: String, types: SurfaceExpr*): SurfaceExpr = TypeAppExpr(name(n), types.toList, at)
    def lambda(param: String, tpe: SurfaceExpr, body: SurfaceExpr): SurfaceExpr =
      ArrowExpr(List(ParamBinder(param, Some(tpe), at)), body, alwaysPi = false, at)
    if (!env.kernelEnv.contains("CCall")) reject("A foreign function needs 'import Foreign.*'", at)
    val (library, sizer, roles) = note.args match {
      case StrLitExpr(lib, libAt) :: StrLitExpr(f, _) :: rest =>
        if (!isLibrary(lib)) reject(s"'$lib' is not the name of a library. Write \"z\" for libz", libAt)
        (lib, f, rest)
      case _ => reject("Expected the name of a library", at)
    }
    val symbol = decl.body match {
      case StrLitExpr(s, _) if isName(s) => s
      case other => reject("Expected the name of a C function", other.span)
    }

    def whole(t: Term): Option[String] = t match {
      case Term.Const("CInt") => Some("i32")
      case Term.Const("CUInt") => Some("u32")
      case Term.Const("CInt64") => Some("i64")
      case Term.Const("CUInt64") => Some("u64")
      case Term.Const("CLong") => Some("long")
      case Term.Const("CULong") => Some("ulong")
      case Term.Const("CSize") => Some("size")
      case _ => None
    }
    def core(tpe: SurfaceExpr): Term = {
      val metas = new MetaContext(None)
      Elaborator.elaborateType(env, metas, LocalCtx.empty, tpe).fold(d => break(Left(d)), metas.zonk(_, 0))
    }
    def length(t: Term, where: Span): String = whole(t).getOrElse(reject("The length needs an integer type of C, such as CInt or CSize", where))
    def kind(t: Term, where: Span): (Boolean, Kind) = t match {
      case Term.App(Term.Ind("Option"), inner) => kind(inner, where) match {
        case (false, k @ (Kind.Text | _: Kind.Sized | _: Kind.Pointer)) => (true, k)
        case _ => reject("Only an address can be NULL: a text, bytes or a foreign type", where)
      }
      case t if whole(t).nonEmpty => (false, Kind.Whole(whole(t).get))
      case Term.Const("CPointer") => (false, Kind.Address)
      case Term.Ind("Float64") => (false, Kind.Real)
      case Term.StrType => (false, Kind.Text)
      case Term.App(Term.App(Term.Const("Sized"), of), n) => of match {
        case Term.StrType => (false, Kind.Sized(false, length(n, where)))
        case Term.Ind("Bytes") => (false, Kind.Sized(true, length(n, where)))
        case _ => reject("'Sized' takes String or Bytes", where)
      }
      case Term.App(Term.Const("Room"), n) => (false, Kind.Room(length(n, where)))
      case Term.Ind("Bytes") => reject("C needs the length of bytes. Write Sized[Bytes, CSize], or another type of the length", where)
      case Term.ZType | Term.Ind("BigUInt") => reject("Say which integer type of C this is, such as CInt or CSize", where)
      case Term.Ind(n) => env.kernelEnv.defs.get(closerOf(n)).map(_.body) match {
        case Some(Term.StrLit(how)) => (false, Kind.Pointer(n, how.dropWhile(_ != ' ').drop(1)))
        case _ => reject(s"'${LocalNames.readable(n)}' is not a type of C. Declare it with: foreign \"$library\" type ${LocalNames.readable(n)}", where)
      }
      case _ => reject("This type cannot be passed to C. Use CInt, CSize, Float64, String, Sized or a foreign type", where)
    }
    def code(k: Kind): String = k match {
      case Kind.Whole(c) => c
      case Kind.Real => "f64"
      case Kind.Text => "str"
      case Kind.Sized(bytes, n) => s"sized:${if (bytes) "bytes" else "str"}:$n"
      case Kind.Pointer(n, f) => s"ptr:${LocalNames.readable(n)}:$f"
      case Kind.Room(n) => s"room:$n"
      case Kind.Address => "address"
    }
    def plain(k: Kind): SurfaceExpr = k match {
      case Kind.Whole(_) | Kind.Address => name("BigInt")
      case Kind.Real => name("Float64")
      case Kind.Text | Kind.Sized(false, _) => name("String")
      case Kind.Sized(true, _) | Kind.Room(_) => name("Bytes")
      case Kind.Pointer(n, _) => name(n)
    }
    def tpe(optional: Boolean, k: Kind): SurfaceExpr = if (optional) generic("Option", plain(k)) else plain(k)

    def give(k: Kind, x: SurfaceExpr): SurfaceExpr = k match {
      case Kind.Text | Kind.Sized(false, _) => CallExpr(member("CValue", "Text"), List(x), at)
      case Kind.Sized(true, _) => CallExpr(member("CValue", "Data"), List(x), at)
      case Kind.Real => CallExpr(member("CValue", "Number"), List(CallExpr(name("floatBits"), List(x), at)), at)
      case Kind.Pointer(_, _) => CallExpr(member("CValue", "Number"), List(SelectExpr(x, "handle", at)), at)
      case _ => CallExpr(member("CValue", "Number"), List(x), at)
    }
    /** A function that reads a result. */
    def take(optional: Boolean, k: Kind): SurfaceExpr =
      if (optional) lambda("v", name("CValue"), CallExpr(generic("cOptional", plain(k)), List(name("v"), take(false, k)), at))
      else {
        def number(make: SurfaceExpr) =
          lambda("v", name("CValue"), CallExpr(generic("cNumber", plain(k)), List(name("v"), lambda("n", name("BigInt"), make)), at))
        k match {
          case Kind.Text | Kind.Sized(false, _) => name("cText")
          case Kind.Sized(true, _) | Kind.Room(_) => name("cData")
          case Kind.Real => number(CallExpr(name("floatFromBits"), List(name("n")), at))
          case Kind.Pointer(n, _) => number(CallExpr(name(n), List(name("n")), at))
          case _ => number(name("n"))
        }
      }

    val inputs = List.newBuilder[ParamBinder]
    val given_ = List.newBuilder[SurfaceExpr]
    val codes = List.newBuilder[String]
    val results = List.newBuilder[(Boolean, Kind)]
    for ((p, role) <- decl.valueParams.zip(roles)) {
      val written = p.typeAnnotation.get
      val (optional, k) = kind(core(written), written.span)
      val mark = if (optional) "?" else ""
      role match {
        case VarExpr("out", _) =>
          k match {
            case Kind.Room(_) =>
              inputs += ParamBinder(p.name, Some(name("BigInt")), p.span)
              given_ += CallExpr(member("CValue", "Number"), List(VarExpr(p.name, at)), at)
              codes += code(k)
            case Kind.Address => reject("Declare the pointer with 'foreign \"library\" type Name'", written.span)
            case _ => codes += s">$mark${code(k)}"
          }
          results += optional -> k
        case VarExpr("in", _) =>
          k match {
            case Kind.Address => reject("An address can only be a constant, such as '= 0'", written.span)
            case Kind.Room(_) => reject("'Room' is for 'out' parameters", written.span)
            case _ => ()
          }
          val owned = k.isInstanceOf[Kind.Pointer] && p.passing.contains("own")
          inputs += p.copy(typeAnnotation = Some(tpe(optional, k)))
          given_ += (if (optional) CallExpr(TypeAppExpr(name("cMaybe"), List(plain(k), name("CValue")), at), List(VarExpr(p.name, at), member("CValue", "Null"), lambda("x", plain(k), give(k, name("x")))), at)
            else give(k, VarExpr(p.name, at)))
          codes += s"$mark${if (owned) "own:" else ""}${code(k)}"
        case constant =>
          val n = constant match {
            case IntLitExpr(v, _) => BigInt(v)
            case ZLitExpr(v, _) => v
            case LargeLitExpr(v, _) => v
            case UnaryOpExpr("-", IntLitExpr(v, _), _) => -BigInt(v)
            case UnaryOpExpr("-", ZLitExpr(v, _), _) => -v
            case UnaryOpExpr("-", LargeLitExpr(v, _), _) => -v
            case other => reject("Expected a whole number", other.span)
          }
          k match {
            case Kind.Address => codes += s"=address:$n"
            case Kind.Whole(c) =>
              val bits = if (c.endsWith("32")) 32 else 64
              val unsigned = c == "size" || c.startsWith("u")
              if (if (unsigned) n < 0 || n.bitLength > bits else n.bitLength >= bits) reject(s"$n does not fit the type", written.span)
              codes += s"=$c:$n"
            case _ => reject("Only an integer or CPointer can be a constant", written.span)
          }
      }
    }
    if (decl.valueParams.length > MostParams) reject(s"A foreign function can have at most $MostParams parameters", at)
    val returned = decl.returnType.get
    val resultCode = core(returned) match {
      case Term.Ind("Unit") if sizer.isEmpty => "void"
      case t =>
        val (optional, k) = kind(t, returned.span)
        k match {
          case Kind.Address | Kind.Room(_) => reject("Declare the pointer with 'foreign \"library\" type Name'", returned.span)
          case Kind.Sized(_, _) if sizer.isEmpty => reject("Say which function gives the length: sized by some_function", returned.span)
          case Kind.Sized(_, _) => if (!isName(sizer)) reject("Expected the name of a C function", at)
          case _ => if (sizer.nonEmpty) reject("'sized by' needs a result of the type Sized", returned.span)
        }
        results.addOne(optional -> k)
        (if (optional) "?" else "") + code(k) + (if (sizer.isEmpty) "" else s":$sizer")
    }
    // The result of the function comes first, then those of the `out` parameters.
    val read = results.result() match {
      case all if resultCode == "void" => all
      case all => all.last :: all.init
    }

    def together(rs: List[(Boolean, Kind)]): SurfaceExpr = rs match {
      case Nil => name("Unit")
      case List((o, k)) => tpe(o, k)
      case (o, k) :: rest => generic("Pair", tpe(o, k), together(rest))
    }
    val values = generic("List", name("CValue"))
    def reader(rs: List[(Boolean, Kind)]): SurfaceExpr = rs match {
      case Nil => name("cNothing")
      case List((o, k)) => lambda("vs", values, CallExpr(generic("cLast", tpe(o, k)), List(name("vs"), take(o, k)), at))
      case (o, k) :: rest =>
        lambda("vs", values, CallExpr(generic("cAnd", tpe(o, k), together(rest)), List(name("vs"), take(o, k), reader(rest)), at))
    }
    val result = together(read)
    val signature = (library :: symbol :: resultCode :: codes.result()).mkString(" ")
    val arguments = given_.result().foldRight[SurfaceExpr](generic0("List", "Nil", at))((x, rest) =>
      CallExpr(TypeAppExpr(member("List", "Cons"), List(name("CValue")), at), List(x, rest), at))
    val reply = lambda("r", name("HostReply"), CallExpr(generic("cReply", result), List(name("r"), reader(read)), at))
    Right(decl.copy(annotations = decl.annotations.filterNot(_.name == "foreign"), valueParams = inputs.result(),
      returnType = Some(generic("CCall", result)), body = CallExpr(TypeAppExpr(member("CCall", "Mk"), List(result), at), List(StrLitExpr(signature, at), arguments, reply), at)))
  }

  private def generic0(owner: String, n: String, at: Span): SurfaceExpr =
    TypeAppExpr(SelectExpr(VarExpr(owner, at), n, at), List(VarExpr("CValue", at)), at)
}
