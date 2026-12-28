import Lean
import Tautic.RustSource

/- Compares the Rust kernel with the generated files and the caller rules.
   This runs every time, also when Lake has cached all proof modules. The
   elaborator only proposes the intervening strings. The Lean kernel checks
   that they give the text of include_str. Run it with an absolute path. -/
open Lean Elab Term Tautic.Control.Rust.Caller.Source
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def controlText := include_str "../../rust/kernel/src/control.rs"
theorem control_source : controlText = Tautic.Control.Rust.source := by
  decide +kernel
#print axioms control_source

-- What decides about scopes, bodies and rules may occur only in the parts.
private def covered := ["enter_argument", "enter_fresh", "enter_fields", "enter_selves", "unfolds(",
  "policy::", "self.body(", "same_body(", "open_many(", "quote_term(", "convertible_terms("]
-- In the evaluator every scope comes from these.
private def binding := ["heap.bind(", "heap.scopes.push(", "unfold(", "branch_for(", "V::Match, 0", "V::Fix, 0", "V::Mutual, 0"]

private def decompose (file source : String) (parts : List String) : Except String (List String) := do
  let mut rest := source
  let mut result := #[]
  for p in parts do
    let [before,after] := rest.splitOn p
      | throw s!"{file}.rs: absent or ambiguous caller rule starting at {p.take 96}"
    result := result.push before
    rest := after
  result := result.push rest
  for gap in result do
    for name in if file == "eval" then covered ++ binding else covered do
      if (gap.splitOn name).length > 1 then throw s!"{file}.rs: uncovered {name} in caller context"
  return result.toList

private def sources : TermElabM System.FilePath := do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "absolute path required"
  return dir / "../../rust/kernel/src"

private def gaps (file : String) (parts : List String) : TermElabM Expr := do
  let source ← IO.FS.readFile ((← sources) / (file ++ ".rs"))
  if source.contains '\r' then throwError "{file}.rs: use LF as specified by .gitattributes"
  match decompose file source parts with
  | .ok gs => return toExpr gs
  | .error msg => throwError msg

elab "evalContext%" : term => gaps "eval" evalParts
private def evalText := include_str "../../rust/kernel/src/eval.rs"
private def evalContext : List String := evalContext%
theorem eval_source : evalText = fill evalParts evalContext := by
  exact rfl
#print axioms eval_source

elab "checkContext%" : term => gaps "check" checkParts
private def checkText := include_str "../../rust/kernel/src/check.rs"
private def checkContext : List String := checkContext%
theorem check_source : checkText = fill checkParts checkContext := by
  exact rfl
#print axioms check_source

elab "envContext%" : term => gaps "env" envParts
private def envText := include_str "../../rust/kernel/src/env.rs"
private def envContext : List String := envContext%
theorem env_source : envText = fill envParts envContext := by
  exact rfl
#print axioms env_source

elab "farkasContext%" : term => gaps "farkas" farkasParts
private def farkasText := include_str "../../rust/kernel/src/farkas.rs"
private def farkasContext : List String := farkasContext%
theorem farkas_source : farkasText = fill farkasParts farkasContext := by
  exact rfl
#print axioms farkas_source

elab "terminationContext%" : term => gaps "termination" terminationParts
private def terminationText := include_str "../../rust/kernel/src/termination.rs"
private def terminationContext : List String := terminationContext%
theorem termination_source : terminationText = fill terminationParts terminationContext := by
  exact rfl
#print axioms termination_source

-- The other files of the kernel use none of these functions.
run_elab do
  let mut others := 0
  for entry in ← (← sources).readDir do
    if ["eval.rs", "check.rs", "env.rs", "farkas.rs", "termination.rs", "control.rs", "policy.rs"].contains entry.fileName then
      continue
    let source ← IO.FS.readFile entry.path
    for name in covered do
      if (source.splitOn name).length > 1 then throwError "{entry.fileName}: uncovered {name}"
    others := others + 1
  logInfo m!"No caller rule in the {others} other files of the kernel"

-- Regression controls for the source boundary. These run only on strings,
-- never on the checkout, and are not premises of the theorems above.
#eval show IO Unit from do
  let faults := [
    ("eval", evalText, evalParts, "enter_argument(c.b, self.heap.stack[next])", "enter_argument(0, self.heap.stack[next])"),
    ("eval", evalText, evalParts, "self.terms.member(n, n.b)", "self.terms.member(n, 0)"),
    ("eval", evalText, evalParts, "(1, n.a, Term(n.c))", "(1, n.a, Term(n.b))"),
    ("eval", evalText, evalParts, "unfolds(c, decreasing as usize, next)", "unfolds(c, count as usize, next)"),
    ("eval", evalText, evalParts, "self.terms.select(self.terms.node(Term(c.a)), i)", "Term(c.a)"),
    ("eval", evalText, evalParts, "enter_fields(scope, s, m.num_params)", "enter_fields(scope, s, 0)"),
    ("eval", evalText, evalParts, "b.ctor == s.b", "b.ctor != s.b"),
    ("eval", evalText, evalParts, "if p.ctor != q.ctor || p.arity != q.arity || ", "if p.arity != q.arity || "),
    ("eval", evalText, evalParts, "self.open_many(right, r, depth, count)", "self.open_many(left, r, depth, count)"),
    ("eval", evalText, evalParts, "self.quote(depth + count, v)", "self.quote(depth, v)"),
    ("eval", evalText, evalParts, "self.needed(Term(n.b), 1, scope)", "self.needed(Term(n.b), 2, scope)"),
    ("check", checkText, checkParts, "target == PROP, ind.singleton", "true, ind.singleton"),
    ("check", checkText, checkParts, "(c.fields.len() - 1 - i)", "i"),
    ("env", envText, envParts, "level >= LAST_LEVEL", "false"),
    ("farkas", farkasText, farkasParts, "self.constant >= goal.constant", "true"),
    ("termination", terminationText, terminationParts, "self.place_of(m.scrutinee)? != Place::Unrelated", "true")]
  for (file, text, parts, before, after) in faults do
    let changed := text.replace before after
    if changed == text || (decompose file changed parts).isOk then
      throw (IO.userError s!"undetected change of {file}.rs: {before}")
  -- A rule that is used in one more place.
  for name in covered ++ binding do
    if (decompose "eval" (evalText ++ name) evalParts).isOk then throw (IO.userError s!"undetected use of {name}")
  IO.println s!"Rejected {faults.length} changes of the callers and {(covered ++ binding).length} uses elsewhere"
