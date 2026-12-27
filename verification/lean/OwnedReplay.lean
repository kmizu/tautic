import Tautic.OwnedHeap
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
    let (n, ts) ← num ts
    let (bs, ts) ← many (fun ts => do
      let (k, ts) ← num ts
      return (← exp ts).map (k, ·) id) n ts
    return (.cases x (bs.foldr (fun (k, b) r => .cons k b r) .nil), ts)
  | "X" :: ts => pure (.fail, ts)
  | _ => throw (IO.userError "bad code")

private def flags (s : String) : List (List Bool) := ((s.splitOn "/").drop 1).map fun f => f.toList.map (· == '1')

private def places (M : List Path) : List String :=
  M.map (fun p => ".".intercalate ((p.1 :: p.2).map toString)) |>.eraseDups

/-- Compares the answers of Recheck.scala with those of the checker in the proof. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a file")
  let mut yes := 0
  let mut no := 0
  for line in ← IO.FS.lines file do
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
    unless same do throw (IO.userError s!"Scala and Lean differ: {line}")
    if result.isSome then yes := yes + 1 else no := no + 1
  if yes == 0 || no == 0 then throw (IO.userError "one of the answers never occurs")
  IO.println s!"Ownership: {yes} accepted and {no} rejected pieces of run-time code agree"
