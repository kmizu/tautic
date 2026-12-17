import Tautic.ScalaControl
import Tautic.Policy
open Tautic.Policy

-- No parsed user text is interpolated. All names are fixed below.
private structure Code where text : String

private instance : Ops Code := ⟨
  fun a b => ⟨s!"({a.text} && {b.text})"⟩,
  fun a b => ⟨s!"({a.text} || {b.text})"⟩,
  fun a => ⟨"!" ++ a.text⟩⟩

private def emit (name : String) (args : List String) (expr : Code) : String :=
  let params := String.intercalate ", " (args.map (· ++ ": Boolean"))
  s!"  def {name}({params}): Boolean =\n    {expr.text}\n"

private def two (name : String) (f : Code → Code → Code) (x y : String) :=
  emit name [x,y] (f ⟨x⟩ ⟨y⟩)

private def three (name : String) (f : Code → Code → Code → Code) (x y z : String) :=
  emit name [x,y,z] (f ⟨x⟩ ⟨y⟩ ⟨z⟩)

private def four (name : String) (f : Code → Code → Code → Code → Code) (x y z w : String) :=
  emit name [x,y,z,w] (f ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨w⟩)

private def source : String :=
  "package tautic.kernel\n\n// Generated from verification/lean/Tautic/Policy.lean by Generate.lean.\n" ++
  "private[kernel] object LeanPolicy {\n" ++ String.intercalate "\n" [
    two "levelOK" levelOK "negative" "exhausted",
    three "elimination" elimination "sourceProp" "targetProp" "singleton",
    two "singletonField" singletonField "proof" "forced",
    four "primitiveBool" primitiveBool "small" "closed" "trueFalse" "falseTrue",
    four "primitiveEq" primitiveEq "prop" "canonicalParams" "canonicalIndex" "onlyRefl",
    three "recursiveChild" recursiveChild "sameFamily" "tracked" "recursiveField",
    four "linearImplication" linearImplication "zeroCoefficients" "positiveConstant" "sameCoefficients" "enoughSlack"
  ] ++ "}\n"

def main (args : List String) : IO Unit := do
  for (name, expected) in [("LeanPolicy", source), ("LeanControl", Tautic.Control.Scala.source)] do
    let file := "../../kernel/src/main/scala/tautic/kernel/" ++ name ++ ".scala"
    if args == ["--write"] then IO.FS.writeFile file expected
    else if args == ["--check"] then
      unless (← IO.FS.readFile file).replace "\r\n" "\n" == expected do
        throw (IO.userError s!"{name}.scala differs from Lean definitions. Review and regenerate with lake env lean --run Generate.lean --write")
      IO.println s!"{name}.scala matches the verified control flow"
    else throw (IO.userError "supply --write or --check")
