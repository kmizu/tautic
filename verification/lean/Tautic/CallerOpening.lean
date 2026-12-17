import Tautic.CallerRuntime

namespace Tautic.Control.Caller
open Recursive

-- A readback or comparison visit records both the expression to evaluate
-- and the depth at which its result will be quoted/compared.
inductive Open where
  | one (body : Closure)
  | branch (b : Branch)
  | member (group : List Member) (d : Member)

def Open.body : Open → Closure
  | .one b => b
  | .branch b => ⟨b.capturedEnv,b.bodyTerm⟩
  | .member _ m => m.bodyClosure

def Open.width : Open → Nat
  | .one _ => 1
  | .branch b => b.fieldNames.length
  | .member ds _ => ds.length

def Open.size : Open → Nat
  | .one _ => (Path.one (ρ := Unit)).read ()
  | .branch b => arity.read b
  | .member ds _ => blockSize.read ds

def Open.record : Open → Request
  | .one b => beta.read b
  | .branch b => iota.read b
  | .member _ m => selected.read m

def under : Path (Nat × Nat) Nat := .plus .first (.rest .here)

-- Scala shares a count between the two sides of a checked zip.
def Open.start (n depth count : Nat) (o : Open) : Step Value :=
  let h := Scala.target (engine n)
  match o with
  | .one b => invoke (h .applyClosure (betaCall b (freshVar.read depth)))
  | _ => invoke (h .openClosure { o.record with depth, count })

def Open.spec (n depth : Nat) (o : Open) : Step Value :=
  invoke ((reference n).eval
    (((List.range o.width).map fun i => fresh (depth+i)).reverse ++ o.body.capturedEnv)
    o.body.bodyTerm)

theorem Open.size_eq (o : Open) : o.size = o.width := by cases o <;> rfl

theorem Open.start_eq (n d k : Nat) (o : Open) (h : k = o.width) :
    o.start n d k = o.spec n d := by
  subst k
  cases o <;> simp only [start, recursive_callers, Scala.target_eq, handler_correct,
    model, specification, modelJob, resume, spec]
  · simp only [width, List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, Nat.add_zero, List.reverse_cons, List.reverse_nil]
    rfl
  · rfl
  · rfl

theorem Open.call (n d : Nat) (o : Open) :
    (o.start n d o.size).run = Scala.target (runtime n) .openClosure
      { input o.body.capturedEnv o.body.bodyTerm with depth := d, count := o.width } := by
  rw [start_eq n d _ o o.size_eq, target_model]
  rfl

def visit {α : Type} (next : Nat → Value → Step α) (n d : Nat) (o : Open) : Step α := do
  let x ← o.start n d o.size
  next (under.read (d,o.size)) x

theorem visit_correct {α : Type} (next : Nat → Value → Step α) (n d : Nat) (o : Open) :
    visit next n d o = (do let x ← o.spec n d; next (d + o.width) x) := by
  unfold visit
  rw [o.size_eq, o.start_eq n d _ rfl]
  rfl

abbrev Compare := Nat → Value → Value → Step Bool

def pair (cmp : Compare) (n d : Nat) (a b : Open) : Step Bool := do
  let x ← (lhs.read (a,b)).start n d a.size
  let y ← (rhs.read (a,b)).start n d a.size
  cmp (under.read (d,a.size)) x y

def pairSpec (cmp : Compare) (n d : Nat) (a b : Open) : Step Bool := do
  let x ← a.spec n d
  let y ← b.spec n d
  cmp (d+a.width) x y

theorem pair_correct (cmp n d a b) (h : Open.width a = Open.width b) :
    pair cmp n d a b = pairSpec cmp n d a b := by
  simp only [pair,lhs,rhs,Path.read]
  rw [a.size_eq, a.start_eq n d _ rfl, b.start_eq n d _ h]
  rfl

-- The non-lambda side of an eta comparison is an application, never an
-- opening; order matters if either side fails or consumes the last tick.
def eta (left : Bool) (cmp : Compare) (n d : Nat) (b : Closure) (v : Value) : Step Bool := do
  let fn := (Open.one b).start n d 1
  let arg := invoke ((engine n).apply v (freshVar.read d))
  let x ← if left then fn else arg
  let y ← if left then arg else fn
  cmp (under.read (d,1)) x y

theorem eta_correct (left cmp n d b v) :
    eta left cmp n d b v = (do
      let fn := (Open.one b).spec n d
      let arg := invoke ((reference n).apply v (fresh d))
      let x ← if left then fn else arg
      let y ← if left then arg else fn
      cmp (d+1) x y) := by
  unfold eta
  rw [Open.start_eq n d 1 (.one b) rfl, recursive_callers]
  rfl

def both (a b : Step Bool) : Step Bool := do
  if ← a then b else return false

def zipped {α : Type} (f : α → α → Step Bool) (xs ys : List α) : Step Bool :=
  if xs.length == ys.length then
    (xs.zip ys).foldr (fun p rest => both (f p.1 p.2) rest) (pure true)
  else pure false

def walk {α : Type} (f : α → α → Step Bool) : List α → List α → Step Bool
  | [], [] => pure true
  | x::xs, y::ys => both (f x y) (walk f xs ys)
  | _, _ => pure false

theorem zipped_eq {α : Type} (f g : α → α → Step Bool) (xs ys : List α)
    (agree : xs.length = ys.length → ∀ x y, f x y = g x y) :
    zipped f xs ys = if xs.length = ys.length then walk g xs ys else pure false := by
  unfold zipped
  simp only [beq_iff_eq]
  split
  · rename_i h
    rw [show f = g from funext fun x => funext (agree h x)]
    clear agree
    induction xs generalizing ys with
    | nil => cases ys <;> first | rfl | simp at h
    | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys => simp only [List.zip_cons_cons, List.foldr_cons, walk, ih ys (by simpa using h)]
  · rfl

def compareBranches (cmp : Compare) (n d : Nat) (xs ys : List Branch) :=
  zipped (fun x y =>
    if (Path.field .here Field.ctor).read x == (Path.field .here Field.ctor).read y &&
        arity.read x == arity.read y then
      pair cmp n d (.branch x) (.branch y)
    else pure false) xs ys

theorem branches_correct (cmp n d xs ys) :
    compareBranches cmp n d xs ys =
      if xs.length = ys.length then walk (fun x y =>
        if x.constructorName = y.constructorName ∧ x.fieldNames.length = y.fieldNames.length then
          pairSpec cmp n d (.branch x) (.branch y)
        else pure false) xs ys else pure false := by
  apply zipped_eq
  intro _ x y
  simp only [Bool.and_eq_true, beq_iff_eq, arity, Path.read, Field.read]
  split
  · rename_i h
    exact pair_correct _ _ _ _ _ h.2
  · rfl

def compareMembers (cmp : Compare) (n d i j : Nat) (xs ys : List Member) :=
  if i == j then
    zipped (fun x y =>
      if recIndex.read x == recIndex.read y then
        both (cmp d ((Path.field .here Field.memberType).read x)
          ((Path.field .here Field.memberType).read y))
          (pair cmp n d (.member xs x) (.member ys y))
      else pure false) xs ys
  else pure false

theorem members_correct (cmp n d i j xs ys) :
    compareMembers cmp n d i j xs ys =
      if i = j then
        if xs.length = ys.length then walk (fun x y =>
          if x.recursiveArgIndex = y.recursiveArgIndex then
            both (cmp d x.fixType y.fixType) (pairSpec cmp n d (.member xs x) (.member ys y))
          else pure false) xs ys else pure false
      else pure false := by
  simp only [compareMembers, beq_iff_eq]
  split
  · apply zipped_eq
    intro h x y
    rw [pair_correct cmp n d (.member xs x) (.member ys y) h]
    rfl
  · rfl

end Tautic.Control.Caller
