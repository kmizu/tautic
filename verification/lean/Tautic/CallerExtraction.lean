import Tautic.CallerSyntax

namespace Tautic.Control.Caller
open Recursive

abbrev Defs := List (Nat × Value × Expr)
abbrev Branches := List (String × Nat × Expr)
abbrev Request := Input Value Expr Data

-- Binder spellings are retained up to the boundary with the nameless model.
def eraseBranch (b : MatchBranch) := (b.ctorName, b.fieldNames.length, b.body)
def eraseMember (m : Member) := (m.recursiveArgIndex, m.fixType, m.bodyClosure.bodyTerm)
def eraseDef (m : Definition × Value) := (m.1.recArgIdx, m.2, m.1.body)

def captureBranches (env : List Value) (bs : List MatchBranch) :=
  bs.map fun b => branchCapture.read (b,env)

def captureMembers (env : List Value) (ds : List (Definition × Value)) :=
  ds.map fun d => memberCapture.read (d.1,d.2,env)

def lookup (bs : List Branch) (name : String) :=
  search.read (bs,name)

def parameters {α : Type} (db : Registry) (f : String) (ps : List α) :=
  match db f with
  | none => ps.length
  | some binders => binders.length

theorem parameter_correct (db f ps) :
    parameterCount.read (db,f,ps) = parameters db f ps := by
  change ((db f).map List.length).getD ps.length = _
  unfold parameters
  cases db f <;> rfl

-- Comparison of first success, including duplicates and no matching name.
theorem branch_search (bs : List MatchBranch) (c : List Value) (name : String) :
    (lookup (captureBranches c bs) name).map iota.read =
    ((bs.map eraseBranch).find? fun b => b.1 == name).map (fun b => input c b.2.2) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [lookup, search, Path.read, captureBranches, List.map_cons, List.find?_cons] at ih ⊢
    simp only [branchCapture, eraseBranch, Path.read, Field.read] at ih ⊢
    cases b.ctorName == name
    · exact ih
    · rfl

def branchCall (db : Registry) (f : String) (ps : List Value) (bs : List Branch)
    (actual name : String) (args : List Value) : Except Failure Request := do
  if actual != f then throw .notData
  let n := parameterCount.read (db,f,ps)
  let some b := lookup bs name | throw .missingBranch
  return { iota.read b with arguments := args, parameters := n }

def branchSpec (p : Data) (actual name : String) (args : List Value) : Except Failure Request := do
  if actual != p.family then throw .notData
  let some (_,_,body) := p.branches.find? (fun b => b.1 == name) | throw .missingBranch
  return { input p.captured body with arguments := args, parameters := p.numParams }

def payload (db : Registry) (f : String) (ps : List Value) (m : Value) (bs : List MatchBranch)
    (c : List Value) : Data :=
  ⟨f,parameters db f ps,ps,m,bs.map eraseBranch,c⟩

theorem branch_correct (db f ps m bs c actual name args) :
    branchCall db f ps (captureBranches c bs) actual name args =
    branchSpec (payload db f ps m bs c) actual name args := by
  simp only [branchCall, branchSpec, payload, parameter_correct]
  have search := branch_search bs c name
  cases h : lookup (captureBranches c bs) name <;>
    cases e : (bs.map eraseBranch).find? (fun b => b.1 == name) <;>
      simp only [h,e, Option.map_some, Option.map_none, Option.some.injEq] at search
  · rfl
  · contradiction
  · contradiction
  · simp only [search]

-- Shared captures are a theorem of closure construction. Names and
-- field labels need not agree, nor need distinct members use the same guard.
theorem members_erase (ds c) :
    (captureMembers c ds).map eraseMember = ds.map eraseDef := by
  simp only [captureMembers, List.map_map]; rfl

theorem members_share (ds c) (m) (h : m ∈ captureMembers c ds) :
    m.bodyClosure.capturedEnv = c := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

def betaCall (b : Closure) (x : Value) := { beta.read b with argument := x }

theorem beta_correct (c b x) :
    betaCall (closeBody.read (c,b)) x = { input c b with argument := x } := rfl

def blockSpec (flag : Bool) (i : Nat) (ds : Defs) (c : List Value) (es : Stack) (x : Value) :=
  ds[i]?.map fun d => { input c d.2.2 with
    spine := es ++ [Frame.app x], decreasing := d.1, count := ds.length
    self := fun k => Value.block flag k ds c []
    blocked := Value.block flag i ds c (es ++ [Frame.app x]) }

-- Read the body and guard of exactly the selected member. The head
-- carries the whole group. Re-entering a sibling changes only the index.
def mutualCall (ds : List Member) (i : Nat) (es : Stack) (x : Value) :=
  (choose.read (ds,i)).map fun d =>
    let stack := nextSpine.read (es,x)
    let head := fun k s => Value.block true k (ds.map eraseMember) d.bodyClosure.capturedEnv s
    { selected.read d with
      spine := stack, decreasing := recIndex.read d, count := blockSize.read ds
      self := fun k => head (selfGroup.index k) []
      blocked := head i stack }

theorem mutual_correct (ds c i es x) :
    mutualCall (captureMembers c ds) i es x =
    blockSpec true i (ds.map eraseDef) c es x := by
  unfold mutualCall blockSpec
  simp only [members_erase]
  simp only [choose, captureMembers, List.getElem?_map, blockSize, Path.read,
    Field.read, List.length_map]
  cases ds[i]? <;> rfl

def fixCall (j : Nat) (a : Value) (b : Closure) (es : Stack) (x : Value) :=
  let stack := nextSpine.read (es,x)
  let head := fun i => Value.block false i [(j,a,b.bodyTerm)] b.capturedEnv
  { beta.read b with
    spine := stack, decreasing := j, count := 1
    self := fun k => head (selfFix.index k) []
    blocked := head 0 stack }

-- The single-fix callback ignores its argument. Only index 0 is ever
-- demanded, so equality is at the job boundary, not function equality.
theorem fix_correct (j a b c es x) :
    some (contract (fixCall j a (closeBody.read (c,b)) es x)) =
      (blockSpec false 0 [(j,a,b)] c es x).map contract := by
  simp only [blockSpec, List.getElem?_cons_zero, Option.map_some, contract, fixCall,
    closeBody, beta, closure, Enter.read, Path.read, Field.read, nextSpine, input,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append]
  rfl

end Tautic.Control.Caller
