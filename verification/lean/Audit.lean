import Tautic.Environment
import Tautic.Rules
import Tautic.Binding
open Tautic.Audit

private def num (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s!"invalid index {s}")
  return n

private def flag : String → IO Bool
  | "true" => pure true
  | "false" => pure false
  | s => throw (IO.userError s!"invalid flag {s}")

private def ids (s : String) : IO (List Nat) :=
  if s.isEmpty then pure [] else (s.splitOn ",").mapM num

open Tautic Tautic.Guards

private def pieces (s : String) (sep := ",") : List String :=
  if s.isEmpty then [] else s.splitOn sep

private def signature (s : String) : IO Signature := do
  let [n,a] := s.splitOn ":" | throw (IO.userError "bad branch")
  return (← num n, ← num a)

private def readSort (s : String) : IO SortK := do
  if s == "P" then return .prop
  let i ← num s
  if i > limit then throw (IO.userError "invalid sort")
  return .type i

private partial def shapeOf : List Char → IO (FieldTy × List Char)
  | 'F' :: xs => pure (.other false, xs)
  | 'X' :: xs => pure (.other true, xs)
  | 'R' :: xs => pure (.selfApp false, xs)
  | 'A' :: xs => pure (.selfApp true, xs)
  | 'N' :: xs => return ((← shapeOf xs).map (.pi true) id)
  | 'P' :: xs => return ((← shapeOf xs).map (.pi false) id)
  | 'I' :: xs => return ((← shapeOf xs).map (.inst false) id)
  | 'J' :: xs => return ((← shapeOf xs).map (.inst true) id)
  | 'B' :: xs => do
    let (l, xs) ← shapeOf xs
    let (r, xs) ← shapeOf xs
    return (.both l r, xs)
  | _ => throw (IO.userError "bad positivity view")

private def readShape (xs : List Char) : IO FieldTy := do
  let (t, []) ← shapeOf xs | throw (IO.userError "bad positivity view")
  return t

private def checkCtor (s : SortK) (raw : String) : IO (List Field) := do
  let [fields, indices] := raw.splitOn "/" | throw (IO.userError "bad constructor")
  let mut fs := []
  let mut shapes := []
  for field in pieces fields do
    let [ty,proof,forced,view] := field.splitOn ":" | throw (IO.userError "bad field")
    let t ← readSort ty
    let p ← flag proof
    unless fieldOK s t && (p == decide (t = .prop)) do
      throw (IO.userError s!"invalid field universe or erasure flag: {field}")
    fs := Field.mk p (← flag forced) :: fs
    shapes := (← readShape view.toList) :: shapes
  unless checkInd shapes (← (pieces indices).mapM flag) do
    throw (IO.userError s!"nonpositive constructor: {raw}")
  return fs.reverse

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected graph file")
  let lines ← IO.FS.lines file
  let mut modules := 0
  let mut classical := 0
  let mut count := 0
  let mut i := 0
  let mut control := false
  let mut matchCount := 0
  let mut inductives := 0
  let mut vars := 0
  while i < lines.size do
    let header := lines[i]!.trim.splitOn " "
    i := i+1
    if let ["end", total] := header then
      unless i == lines.size && modules == (← num total) && modules > 1 && control do
        throw (IO.userError "truncated graph or missing positive control")
      unless matchCount > 0 && inductives > 0 && vars > 0 do throw (IO.userError "missing structural data")
      IO.println s!"Lean structures: {inductives} inductives, {matchCount} matches and {vars} variable occurrences"
      IO.println s!"Lean audit: {modules - 1 - classical} strict environments, {classical} with classical axioms and one axiom control, {count} entries"
      return
    let "module" :: rest := header | throw (IO.userError "expected module")
    let some len := rest.getLast? | throw (IO.userError "missing count")
    let label := String.intercalate " " rest.dropLast
    let n ← num len
    if n == 0 || i+n > lines.size then throw (IO.userError "invalid module length")
    let mut graph : Graph := #[]
    let start := i
    for j in [:n] do
      let [idx,p,t,h,a,f,ds,ax,_] := lines[i]!.splitOn "|" | throw (IO.userError lines[i]!)
      unless (← num idx) == j do throw (IO.userError "non-contiguous indices")
      graph := graph.push ⟨j, ← flag p, ← flag t, ← flag h, ← flag a, ← flag f, ← ids ds, ← ids ax⟩
      i := i+1
    unless checkOrder graph do
      for r in graph do
        unless earlier r do
          throw (IO.userError s!"nondecreasing total dependency in {label}: {lines[start+r.index]!}")
      throw (IO.userError "invalid declaration order")
    unless checkGraph graph do
      for r in graph do
        unless entryOK graph r do
          throw (IO.userError s!"audit failure in {label}: {lines[start+r.index]!}")
      throw (IO.userError "invalid graph")
    if label == "audit-control" then
      unless !control && graph.all (fun e => !e.axioms.isEmpty) && graph.any (·.isAxiom) do
        throw (IO.userError "vacuous axiom control")
      control := true
    else if label.startsWith "classical:" then
      -- The exporter compares the statements. Each entry lists the axioms that it reaches, as checked above.
      unless (graph.filter (·.isAxiom)).size == 3 do throw (IO.userError s!"unexpected axiom in {label}")
      classical := classical + 1
    else if graph.any (fun e => e.isAxiom || !e.axioms.isEmpty) then
      throw (IO.userError s!"unexpected axiom in {label}")
    let some marker := lines[i]? | throw (IO.userError "missing structures")
    let ["views", v] := marker.splitOn " " | throw (IO.userError "invalid structure count")
    i := i+1
    for _ in [:← num v] do
      let some line := lines[i]? | throw (IO.userError "missing structure")
      i := i+1
      match line.splitOn "|" with
      | ["scope", depth, idx, freq] =>
        unless Binding.bound (← num depth) (← num idx) do
          throw (IO.userError s!"unbound variable {idx} at depth {depth} in {label}")
        vars := vars + (← num freq)
      | ["match", name, expected, actual] =>
        let cs ← (pieces expected).mapM signature
        let bs ← (pieces actual).mapM signature
        unless coverage cs bs do throw (IO.userError s!"branch mismatch: {label} {name}")
        matchCount := matchCount + 1
      | ["ind", name, ty, singleton, simple, constructors] =>
        let s ← readSort ty
        let cs ← (pieces constructors ";").mapM (checkCtor s)
        unless (succK s).isSome && (← flag singleton) == ((← flag simple) && decide (s = .prop) && singletonOK cs) do
          throw (IO.userError s!"invalid sort or singleton flag: {label} {name}")
        inductives := inductives + 1
      | _ => throw (IO.userError s!"invalid structural view: {line}")
    modules := modules+1
    count := count+n
  throw (IO.userError "missing end marker")
