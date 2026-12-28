import Tautic.RustControl
import Tautic.Policy
open Tautic.Policy

-- No parsed user text is interpolated. All names are fixed below.
-- `text` is the expression by itself, and `inner` as a part of another one.
private structure Code where
  text : String
  inner : String

private def binary (op : String) (a b : Code) : Code :=
  let text := a.inner ++ " " ++ op ++ " " ++ b.inner
  ⟨text, "(" ++ text ++ ")"⟩

private instance : Ops Code := ⟨binary "&&", binary "||", fun a => ⟨"!" ++ a.inner, "!" ++ a.inner⟩⟩

private def name (x : String) : Code := ⟨x,x⟩

private def emit (comment name : String) (args : List String) (expr : Code) : String :=
  let params := String.intercalate ", " (args.map (· ++ ": bool"))
  s!"/// {comment}\n#[inline]\npub(crate) fn {name}({params}) -> bool \{\n    {expr.text}\n}\n"

private def two (comment f : String) (g : Code → Code → Code) (x y : String) :=
  emit comment f [x,y] (g (name x) (name y))

private def three (comment f : String) (g : Code → Code → Code → Code) (x y z : String) :=
  emit comment f [x,y,z] (g (name x) (name y) (name z))

private def four (comment f : String) (g : Code → Code → Code → Code → Code) (x y z w : String) :=
  emit comment f [x,y,z,w] (g (name x) (name y) (name z) (name w))

private def source : String :=
  "//! The decisions of the kernel about universes, propositions, recursion and inequalities.\n\n" ++
  "// Generated from verification/lean/Tautic/Policy.lean by Generate.lean. Do not change it by hand.\n\n" ++
  String.intercalate "\n" [
    two "Whether a universe exists and has one above it." "level_ok" levelOK "negative" "exhausted",
    three "Whether a match on a type may give a value of the target universe." "elimination" elimination
      "source_prop" "target_prop" "singleton",
    two "Whether a field of a proof carries no information." "singleton_field" singletonField "proof" "forced",
    four "Whether a type is the usual type of truth values." "primitive_bool" primitiveBool
      "small" "closed" "true_false" "false_true",
    four "Whether a type is the usual equality." "primitive_eq" primitiveEq
      "prop" "canonical_params" "canonical_index" "only_refl",
    three "Whether a field is structurally smaller." "recursive_child" recursiveChild
      "same_family" "tracked" "recursive_field",
    four "Whether one inequality implies another." "linear_implication" linearImplication
      "zero_coefficients" "positive_constant" "same_coefficients" "enough_slack"
  ]

def main (args : List String) : IO Unit := do
  for (name, expected) in [("policy", source), ("control", Tautic.Control.Rust.source)] do
    let file := "../../rust/kernel/src/" ++ name ++ ".rs"
    if args == ["--write"] then IO.FS.writeFile file expected
    else if args == ["--check"] then
      unless (← IO.FS.readFile file).replace "\r\n" "\n" == expected do
        throw (IO.userError s!"{name}.rs differs from Lean definitions. Review and regenerate with lake env lean --run Generate.lean --write")
      IO.println s!"{name}.rs matches the verified control flow"
    else throw (IO.userError "supply --write or --check")
