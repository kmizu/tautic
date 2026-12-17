import Lean
import Tautic.CallerSource

/- Rebuild every run, including when Lake has cached all proof modules.
   The elaborator only proposes the intervening strings. The Lean kernel
   checks reconstruction of the actual include_str with those witnesses. -/
open Lean Elab Term Tautic.Control.Caller.Source
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def decompose (file source : String) (parts : List String) : Except String (List String) := do
  let mut rest := source
  let mut result := #[]
  for p in parts do
    let [before,after] := rest.splitOn p
      | throw s!"{file}.scala: absent or ambiguous caller rule starting at {p.take 96}"
    result := result.push before
    rest := after
  result := result.push rest
  for gap in result do
    for name in ["LeanControl", "applyClosure", "applySpine", "applyMatch("] do
      if (gap.splitOn name).length > 1 then throw s!"{file}.scala: uncovered {name} in caller context"
  return result.toList

private def gaps (file : String) (parts : List String) : TermElabM Expr := do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "absolute path required"
  let source ← IO.FS.readFile (dir / "../../kernel/src/main/scala/tautic/kernel" / (file ++ ".scala"))
  if source.contains '\r' then throwError "{file}.scala: use LF as specified by .gitattributes"
  match decompose file source parts with
  | .ok gs => return toExpr gs
  | .error msg => throwError msg

elab "nbEContext%" : term => gaps "NbE" nbEParts
private def nbEText := include_str "../../kernel/src/main/scala/tautic/kernel/NbE.scala"
private def nbEContext : List String := nbEContext%
theorem nbE_source :
    nbEText = fill nbEParts nbEContext := by
  exact rfl
#print axioms nbE_source

elab "termContext%" : term => gaps "Term" termParts
private def termText := include_str "../../kernel/src/main/scala/tautic/kernel/Term.scala"
private def termContext : List String := termContext%
theorem term_source :
    termText = fill termParts termContext := by
  exact rfl
#print axioms term_source

elab "envContext%" : term => gaps "Env" envParts
private def envText := include_str "../../kernel/src/main/scala/tautic/kernel/Env.scala"
private def envContext : List String := envContext%
theorem env_source :
    envText = fill envParts envContext := by
  exact rfl
#print axioms env_source

elab "typeCheckerContext%" : term => gaps "TypeChecker" typeCheckerParts
private def typeCheckerText := include_str "../../kernel/src/main/scala/tautic/kernel/TypeChecker.scala"
private def typeCheckerContext : List String := typeCheckerContext%
theorem typeChecker_source :
    typeCheckerText = fill typeCheckerParts typeCheckerContext := by
  exact rfl
#print axioms typeChecker_source

elab "terminationContext%" : term => gaps "Termination" terminationParts
private def terminationText := include_str "../../kernel/src/main/scala/tautic/kernel/Termination.scala"
private def terminationContext : List String := terminationContext%
theorem termination_source :
    terminationText = fill terminationParts terminationContext := by
  exact rfl
#print axioms termination_source

-- Regression controls for the source boundary. These run only on strings,
-- never on the checkout, and are not premises of the reconstruction proofs.
#eval show IO Unit from do
  let faults := [
    ("if a == b =>", "if a == a =>"),
    ("defs(selectedIndex)", "defs(0)"),
    ("selected.recursiveArgIndex", "selectedIndex"),
    ("NMutualFix(defs, i)", "NMutualFix(defs, selectedIndex)"),
    ("b2.bodyTerm, depth, arity", "b1.bodyTerm, depth, arity"),
    ("getOrElse(params.length)", "getOrElse(0)"),
    ("val arity = branch.fieldNames.length", "val arity = params.length"),
    ("branch.fieldNames, evalEnv", "branch.fieldNames, Nil"),
    ("fieldIndex = argPosition - paramCount", "fieldIndex = argPosition"),
    ("codRight, freshVar", "codLeft, freshVar"),
    ("level += 1", "level += 2")]
  for (before,after) in faults do
    let changed := nbEText.replace before after
    if changed == nbEText || (decompose "NbE" changed nbEParts).isOk then
      throw (IO.userError s!"undetected caller change: {before}")
  IO.println s!"Rejected {faults.length} Scala caller mutations"
