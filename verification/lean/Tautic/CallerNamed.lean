import Tautic.CallerBridge
import Tautic.CallerProjection

namespace Tautic.Control.Caller
open Recursive

-- Relational interpretation at a call site. Each intermediate must
-- actually be obtained by name in the source schema (Resolves).
def fetch (p : Path ρ α) (r : ρ) (next : α → Prop) :=
  ∃ y, Resolves p r y ∧ next y

theorem fetch_eq (p : Path ρ α) (r : ρ) (next : α → Prop) :
    fetch p r next ↔ next (p.read r) := by simp [fetch,paths_correct]

def enter (op : Enter ρ) (r : ρ) (next : Request → Prop) :=
  fetch op.env r fun e => fetch op.body r fun b => next (input e b)

inductive All (p : Path ρ α) : List ρ → List α → Prop where
  | nil : All p [] []
  | cons {x y xs ys} : Resolves p x y → All p xs ys → All p (x::xs) (y::ys)

def rows (p : Path ρ α) (xs : List ρ) (next : List α → Prop) :=
  ∃ ys, All p xs ys ∧ next ys

theorem rows_eq (p : Path ρ α) (xs : List ρ) (next : List α → Prop) :
    rows p xs next ↔ next (xs.map p.read) := by
  induction xs generalizing next with
  | nil =>
    constructor
    · rintro ⟨_,h,k⟩; cases h; exact k
    · intro h; exact ⟨_,.nil,h⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨ys,h,q⟩
      cases h with
      | cons e t =>
        rw [paths_correct] at e
        subst_vars
        exact (ih (fun zs => next (p.read x :: zs))).mp ⟨_,t,q⟩
    · intro h
      obtain ⟨zs,t,q⟩ := (ih (fun zs => next (p.read x :: zs))).mpr h
      exact ⟨_,.cons ((paths_correct p x _).mpr rfl) t,q⟩

-- Read the Scala source arguments after the common fuel.consume().
-- In particular the temporary 'selected.bodyClosure' is bound only once.
def named (s : Site) (hooks : Hooks) (k : Step Value → Prop) : Prop :=
  match s with
  | .lam _ b c x =>
    fetch closeBody (c,b) fun body =>
    enter beta body fun a => k (invoke (hooks .applyClosure { a with argument := x }))
  | .fix j ty b c es x =>
    fetch closeBody (c,b) fun body =>
    enter beta body fun a =>
    fetch nextSpine (es,x) fun stack =>
    let head := Value.block false 0 [(j,ty,b)] c
    k (invoke (hooks .applyRecursive { a with
      spine := stack, count := 1, decreasing := j
      blocked := head stack, self := fun _ => head [] }))
  | .mutual ds i c es x =>
    rows memberCapture (ds.map fun d => (d.1,d.2,c)) fun ms =>
    fetch choose (ms,i) fun
    | none => k (throw .badSelector)
    | some d =>
      fetch (.field .here .memberBody) d fun body =>
      enter beta body fun a =>
      fetch nextSpine (es,x) fun stack =>
      fetch recIndex d fun j =>
      fetch blockSize ms fun size =>
      let head := fun l => Value.block true l (ms.map eraseMember) c
      k (invoke (hooks .applyRecursive { a with
        spine := stack, count := size, decreasing := j
        blocked := head i stack, self := fun l => head l [] }))
  | .cases db f ps _ bs c actual name args =>
    rows branchCapture (bs.map fun b => (b,c)) fun branches =>
    if actual != f then k (throw .notData) else
    fetch parameterCount (db,f,ps) fun count =>
    fetch search (branches,name) fun
    | none => k (throw .missingBranch)
    | some b => enter iota b fun a =>
      k (invoke (hooks .applyBranch { a with arguments := args, parameters := count }))

theorem named_eq (s : Site) (next : Engine) (k : Step Value → Prop) :
    named s (Scala.target next) (fun body => k (do tick; body)) ↔ k (s.source next) := by
  cases s with
  | lam | fix =>
    simp only [named, enter, fetch_eq]
    rfl
  | «mutual» ds i c es x =>
    have picked (m : Member) (h : choose.read (captureMembers c ds,i) = some m) :
        m.bodyClosure.capturedEnv = c :=
      members_share ds c m (List.mem_of_getElem? (i := i) h)
    have order : (ds.map fun d => (d.1,d.2,c)).map memberCapture.read = captureMembers c ds := by
      rw [List.map_map]; rfl
    simp only [named,rows_eq,fetch_eq,order,Site.source,mutualCall]
    cases h : choose.read (captureMembers c ds,i) with
    | none => rfl
    | some d =>
      simp only [enter,fetch_eq,Option.map_some,picked d h]
      rfl
  | cases db f ps m bs c actual name args =>
    have order : (bs.map fun b => (b,c)).map branchCapture.read = captureBranches c bs := by
      rw [List.map_map]; rfl
    simp only [named,rows_eq,fetch_eq,order,Site.source,branchCall,lookup]
    cases (actual != f) <;> cases search.read (captureBranches c bs,name) <;>
      simp only [Bool.false_eq_true, ↓reduceIte,enter,fetch_eq] <;> rfl

theorem named_execution (s : Site) (fuel : Nat) :
    ∃ r left, left ≤ fuel ∧
      named s (Scala.target (engine fuel))
        (fun body => (do tick; body : Step Value).run fuel = some (r,left)) ∧
      s.observe (reference (fuel+1)) fuel = some (r,left) := by
  obtain ⟨r,left,h,a,b⟩ := all_sites s fuel
  exact ⟨r,left,h,(named_eq s (engine fuel) (fun st => st.run fuel = some (r,left))).mpr a,b⟩

-- Equivalence for *any* proposed result, including the exact error and
-- state. This also rules out a second result reachable by named lookup.
theorem named_iff (s : Site) (n fuel : Nat) (answer : Answer Value Failure Nat) :
    named s (Scala.target (engine n))
      (fun body => (do tick; body : Step Value).run fuel = answer) ↔
      s.observe (reference (n+1)) fuel = answer := by
  rw [named_eq s (engine n) (fun st => st.run fuel = answer), ← arbitrary_site,
    ← show engine (n+1) = layer (engine n) from rfl, recursive_callers]

def namedOpen (o : Open) (n d : Nat) (k : Nat → Step Value → Prop) :=
  let hooks := Scala.target (engine n)
  let many := fun size (r : Request) =>
    fetch under (d,size) fun depth =>
    k depth (invoke (hooks .openClosure { r with depth := d, count := size }))
  match o with
  | .one body =>
    fetch freshVar d fun x =>
    enter beta body fun r =>
    k (d+1) (invoke (hooks .applyClosure { r with argument := x }))
  | .branch b => fetch arity b fun size => enter iota b (many size)
  | .member group m => fetch blockSize group fun size => enter selected m (many size)

theorem named_open_iff (o : Open) (n d : Nat) (k : Nat → Step Value → Prop) :
    namedOpen o n d k ↔ k (d+o.width) (o.spec n d) := by
  rw [← o.start_eq n d _ o.size_eq]
  cases o <;> simp only [namedOpen,fetch_eq,enter] <;> rfl

end Tautic.Control.Caller
