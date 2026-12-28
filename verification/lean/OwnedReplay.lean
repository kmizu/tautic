import Tautic.OwnedFlow
open Tautic.Owned

private def num : List String → IO (Nat × List String)
  | s :: ts => match s.toNat? with
    | some n => pure (n, ts)
    | none => throw (IO.userError s!"invalid number {s}")
  | [] => throw (IO.userError "unexpected end")

private def many {α : Type} (p : List String → IO (α × List String)) : Nat → List String → IO (List α × List String)
  | 0, ts => pure ([], ts)
  | n + 1, ts => do
    let (a, ts) ← p ts
    let (as, ts) ← many p n ts
    return (a :: as, ts)

private def arg : List String → IO (Arg × List String)
  | "w" :: ts => return (← num ts).map Arg.word id
  | "c" :: ts => return (← num ts).map Arg.copy id
  | "m" :: ts => return (← num ts).map Arg.move id
  | "l" :: ts => return (← num ts).map Arg.lend id
  | _ => throw (IO.userError "bad argument")

private partial def exp : List String → IO (Exp × List String)
  | "W" :: ts => return (← num ts).map Exp.word id
  | "C" :: ts => return (← num ts).map Exp.copy id
  | "M" :: ts => return (← num ts).map Exp.move id
  | "D" :: ts => return (← num ts).map Exp.clone id
  | "O" :: ts => do
    let (k, ts) ← num ts
    let (n, ts) ← num ts
    return (← many num n ts).map (Exp.op k) id
  | "K" :: ts => do
    let (c, ts) ← num ts
    let (n, ts) ← num ts
    return (← many arg n ts).map (Exp.con c) id
  | "F" :: ts => do
    let (f, ts) ← num ts
    let (n, ts) ← num ts
    return (← many arg n ts).map (Exp.call f) id
  | "B" :: ts => do
    let (e, ts) ← exp ts
    return (← exp ts).map (Exp.own e) id
  | "A" :: ts => do
    let (x, ts) ← num ts
    return (← exp ts).map (Exp.alias x) id
  | "E" :: ts => do
    let (x, ts) ← num ts
    return (← exp ts).map (Exp.free x) id
  | "S" :: ts => do
    let (x, ts) ← num ts
    let (lo, ts) ← num ts
    let (n, ts) ← num ts
    let (bs, ts) ← many (fun ts => do
      let (k, ts) ← num ts
      return (← exp ts).map (k, ·) id) n ts
    return (.cases x lo (bs.foldr (fun (k, b) r => .cons k b r) .nil), ts)
  | "X" :: ts => pure (.fail, ts)
  | "Y" :: ts => pure (.lost, ts)
  | _ => throw (IO.userError "bad code")

private def flags (s : String) : List (List Bool) := ((s.splitOn "/").drop 1).map fun f => f.toList.map (· == '1')

private def places (M : List Path) : List String :=
  M.map (fun p => ".".intercalate ((p.1 :: p.2).map toString)) |>.eraseDups

private def set (s : String) : IO (List Nat) := (s.splitOn "." |>.filter (· ≠ "")).mapM fun k =>
  match k.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"invalid number {k}")
private def row (s : String) : IO (List (List Nat)) := ((s.splitOn ";").drop 1).mapM set

/-- Where functions can go. Functions and constructors have their rows, and the first set of a function is for its result. -/
private def sameFlow (answer first vars functions constructors code : String) : IO Bool := do
  let some first := first.toNat? | throw (IO.userError "invalid number")
  let vars ← row vars
  let functions ← ((functions.splitOn "/").drop 1).mapM row
  let constructors ← ((constructors.splitOn "/").drop 1).mapM fun s => do
    let k :: _ := s.splitOn ";" | throw (IO.userError "bad row")
    let some k := k.toNat? | throw (IO.userError "invalid number")
    return (k, ← row s)
  let (e, []) ← exp (code.splitOn " ") | throw (IO.userError "code after the end")
  let sets : Sets := {
    first
    params := fun f i => (functions[f]?.getD [])[i + 1]?.getD []
    results := fun f => (functions[f]?.getD [])[0]?.getD []
    fields := fun c i => ((constructors.lookup c).getD [])[i]?.getD [] }
  match flow sets vars e with
  | none => return answer == "no"
  | some S =>
    let told ← set (answer.drop 4)
    return answer.startsWith "yes" && S.all told.contains && told.all S.contains

/-- Compares the answers of `rust/lean/src/recheck.rs` with those of the checker in the proof. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a file")
  let mut yes := 0
  let mut no := 0
  let mut yesFlow := 0
  let mut noFlow := 0
  for line in ← IO.FS.lines file do
    if let [answer, first, vars, functions, constructors, code] := line.splitOn "|" then
      unless ← sameFlow answer first vars functions constructors code do throw (IO.userError s!"Rust and Lean differ: {line}")
      if answer == "no" then noFlow := noFlow + 1 else yesFlow := yesFlow + 1
      continue
    let [answer, own, sig, code] := line.splitOn "|" | throw (IO.userError "bad line")
    let [own] := flags own | throw (IO.userError "bad flags")
    let (e, []) ← exp (code.splitOn " ") | throw (IO.userError "code after the end")
    let result := check (flags sig) ⟨own, (List.range own.length).map (·, [])⟩ [] e
    let same := match result with
      | none => answer == "no"
      | some M =>
        let found := places M
        let told := ((answer.splitOn ",").drop 1).filter (· ≠ "")
        answer.startsWith "yes" && found.length == told.length && told.all found.contains
    unless same do throw (IO.userError s!"Rust and Lean differ: {line}")
    if result.isSome then yes := yes + 1 else no := no + 1
  if yes == 0 || no == 0 || yesFlow == 0 || noFlow == 0 then throw (IO.userError "one of the answers never occurs")
  IO.println s!"Ownership: {yes} accepted and {no} rejected pieces of run-time code agree, and {yesFlow} accepted and {noFlow} rejected on where functions go"
