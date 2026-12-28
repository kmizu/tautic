import Tautic.RustControl
import Tautic.Recursive

/- How the Rust kernel reads the inputs of control.rs from its values.
   A value that waits for an argument is a cell with a scope and a term.
   Paths are typed by what they read, and RustSource.lean renders the very
   same paths that are evaluated here. -/
namespace Tautic.Control.Rust.Caller
open Recursive

-- The kernel computes the types of functions when it needs them, so a term
-- holds them unevaluated. The names of variables are erased.
structure Function where
  domain : Expr
  body : Expr

structure Member where
  decreasing : Nat
  ty : Expr
  body : Expr

structure Group where
  selected : Nat
  members : List Member

structure Arm where
  ctor : String
  arity : Nat
  body : Expr

structure Matching where
  family : String
  numParams : Nat
  arms : List Arm

structure Held (α : Type) where
  scope : List Value
  term : α

inductive Field : Type → Type → Type 1 where
  | scope {α : Type} : Field (Held α) (List Value)
  | body : Field (Held Function) Expr
  | decreasing : Field Member Nat
  | ty : Field Member Expr
  | code : Field Member Expr
  | selected : Field Group Nat
  | size : Field Group Nat
  | numParams : Field Matching Nat
  | arity : Field Arm Nat
  | arm : Field Arm Expr

def Field.read : Field α β → α → β
  | .scope => Held.scope
  | .body => fun h => h.term.body
  | .decreasing => Member.decreasing
  | .ty => Member.ty
  | .code => Member.body
  | .selected => Group.selected
  | .size => fun g => g.members.length
  | .numParams => Matching.numParams
  | .arity => Arm.arity
  | .arm => Arm.body

-- A node of a single function holds its three parts itself. One of a group
-- holds three words for each function. See term.rs.
def Field.render : Field α β → String → String
  | .scope, x => x ++ ".b"
  | .body, x => "self.body(" ++ x ++ ")"
  | .decreasing, x => x ++ ".a"
  | .ty, x => "Term(" ++ x ++ ".b)"
  | .code, x => "Term(" ++ x ++ ".c)"
  | .selected, x => x ++ ".b"
  | .size, x => x ++ ".c / 3"
  | .numParams, x => x ++ ".num_params"
  | .arity, x => x ++ ".arity"
  | .arm, x => x ++ ".body"

inductive Path : Type → Type → Type 1 where
  | here : Path α α
  | first : Path (α × β) α
  | rest : Path β γ → Path (α × β) γ
  | field : Path ρ α → Field α β → Path ρ β
  | one : Path ρ Nat
  | member : Path ρ Group → Path ρ Nat → Path ρ (Option Member)

def Path.read {ρ α : Type} : Path ρ α → ρ → α
  | .here, r => r
  | .first, r => r.1
  | .rest p, r => p.read r.2
  | .field p f, r => f.read (p.read r)
  | .one, _ => 1
  | .member g i, r => (g.read r).members[i.read r]?

def Path.render {ρ α : Type} : Path ρ α → List String → String
  | .here, ns | .first, ns => ns.headD "<missing>"
  | .rest p, ns => p.render ns.tail
  | .field p f, ns => f.render (p.render ns)
  | .one, _ => "1"
  | .member g i, ns => "self.terms.member(" ++ g.render ns ++ ", " ++ i.render ns ++ ")"

def scopeOf {α : Type} : Path (Held α) (List Value) := .field .here .scope
def bodyOf : Path (Held Function) Expr := .field .here .body
def decreasingOf : Path Member Nat := .field .here .decreasing
def typeOf : Path Member Expr := .field .here .ty
def codeOf : Path Member Expr := .field .here .code
def sizeOf : Path Group Nat := .field .here .size
def selectedOf : Path Group (Option Member) := .member .here (.field .here .selected)
def memberAt : Path (Group × Nat) (Option Member) := .member .first (.rest .here)
def dropped : Path Matching Nat := .field .here .numParams
def armBody : Path Arm Expr := .field .here .arm
def armSize : Path Arm Nat := .field .here .arity
def single : Path Member Nat := .one

/-- `open` and `open_later`. -/
def opened (h : Held Function) (x : Value) : Input Value Expr Data :=
  { input (scopeOf.read h) (bodyOf.read h) with argument := x }

theorem open_correct (hooks : Hooks) (h : Held Function) (domain x : Value) :
    applyStep hooks (.binder false domain h.term.body h.scope) x =
      (do tick; invoke (hooks .applyClosure (opened h x))) := rfl

/-- `open_many`: a term under some more variables. -/
def openedMany (c : List Value) (t : Expr) (depth count : Nat) : Input Value Expr Data :=
  { input c t with depth := depth, count := count }

/- Both sides of a comparison get the same variables, whatever their scopes are. -/
theorem same_variables (c d : List Value) (s t : Expr) (depth count : Nat) :
    ∃ vs : List Value, vs.length = count ∧
      binders (openedMany c s depth count) .fresh = vs ++ c ∧
      binders (openedMany d t depth count) .fresh = vs ++ d := by
  refine ⟨((List.range count).map fun i => fresh (depth+i)).reverse, by simp, ?_, ?_⟩ <;>
    exact prepend _ _ _

/-- `branch_for`: the first branch for the constructor gets the arguments after the parameters. -/
def selected (h : Held Matching) (family name : String) (args : List Value) :
    Except Failure (Input Value Expr Data) := do
  if family != h.term.family then throw .notData
  let some arm := h.term.arms.find? (fun b => b.ctor == name) | throw .missingBranch
  return { input (scopeOf.read h) (armBody.read arm) with
    arguments := args, parameters := dropped.read h.term }

def eraseArm (a : Arm) := (a.ctor, a.arity, a.body)

theorem branch_correct (hooks : Hooks) (h : Held Matching) (family name : String) (args : List Value)
    (params : List Value) (motive : Value) :
    caseStep hooks (.ctor family name args)
      ⟨h.term.family, h.term.numParams, params, motive, h.term.arms.map eraseArm, h.scope⟩ =
      (do
        tick
        match selected h family name args with
        | .ok a => invoke (hooks .applyBranch a)
        | .error e => throw e) := by
  have search : (h.term.arms.map eraseArm).find? (fun b => b.1 == name) =
      (h.term.arms.find? fun b => b.ctor == name).map eraseArm := by
    rw [List.find?_map]; rfl
  unfold caseStep selected
  simp only [search]
  congr 1; funext _
  by_cases other : (family != h.term.family) = true
  · simp only [other, ↓reduceIte]; rfl
  · simp only [other, Bool.false_eq_true, ↓reduceIte]
    cases h.term.arms.find? (fun b => b.ctor == name) <;> rfl

-- `ev` stands for the types, which the model computes at once.
def eraseMember (ev : Expr → Value) (m : Member) := (m.decreasing, ev m.ty, m.body)

def group (ev : Expr → Value) (flag : Bool) (h : Held Group) (i : Nat) (es : Stack) : Value :=
  .block flag i (h.term.members.map (eraseMember ev)) h.scope es

/-- What `apply_stack` passes to `unfolds` and `enter_selves` for a function with the eliminators
    `old` and the arguments `new` on the stack. -/
def unfolded (ev : Expr → Value) (flag : Bool) (h : Held Group) (old : Stack) (new : List Value) :
    Option (Input Value Expr Data) :=
  (selectedOf.read h.term).map fun m =>
    let spine := old ++ new.map .app
    { input (scopeOf.read h) (codeOf.read m) with
      spine := spine, decreasing := decreasingOf.read m, count := sizeOf.read h.term
      self := fun k => group ev flag h k []
      blocked := group ev flag h h.term.selected spine }

/- For one argument these are the inputs of the model, also for the function
   that an index selects, and for a selection that is not there. -/
theorem unfold_correct (hooks : Hooks) (ev flag h old x) :
    applyStep hooks (group ev flag h h.term.selected old) x =
      (do
        tick
        match unfolded ev flag h old [x] with
        | some a => invoke (hooks .applyRecursive a)
        | none => throw .badSelector) := by
  unfold applyStep group unfolded
  simp only [selectedOf, Path.read, Field.read, List.getElem?_map]
  congr 1; funext _
  cases h.term.members[h.term.selected]? with
  | none => rfl
  | some m => simp only [Option.map_some, eraseMember, sizeOf, Path.read, Field.read, List.length_map]; rfl

/-- A single function is a group of its own, whose number of functions is the constant one. -/
theorem single_correct (ev c m old new) :
    unfolded ev false ⟨c, ⟨0, [m]⟩⟩ old new = some { input c m.body with
      spine := old ++ new.map .app, decreasing := decreasingOf.read m, count := single.read m
      self := fun k => group ev false ⟨c, ⟨0, [m]⟩⟩ k []
      blocked := group ev false ⟨c, ⟨0, [m]⟩⟩ 0 (old ++ new.map .app) } := rfl

/-- With any number of arguments, the kernel does what the model specifies for all of them. -/
theorem unfold_all (ev flag h old new a) (known : unfolded ev flag h old new = some a)
    (blocked : ready old a.decreasing a.isCtor = false) :
    unfoldJob a old new = some (specification .applyRecursive a) := by
  apply unfold_job _ _ _ _ blocked
  unfold unfolded at known
  cases e : selectedOf.read h.term with
  | none => rw [e] at known; cases known
  | some m => rw [e] at known; cases known; rfl

/-- The loop of `unfold`, which binds arguments as long as the body is a function. -/
def bindAll (env : List Value) : Expr → List Value → List Value × Expr × List Value
  | .binder false _ body, x :: xs => bindAll (x :: env) body xs
  | t, xs => (env, t, xs)

/- That gives the same as making a function for each argument and applying it,
   for calls in which a function evaluates to itself in its scope. -/
theorem bind_all (c : Engine)
    (function : ∀ e a b, ∃ v, c.eval e (.binder false a b) = fun s => some (.ok (.binder false v b e), s))
    (apply : ∀ v b e x, c.apply (.binder false v b e) x = c.eval (x :: e) b)
    (env : List Value) (t : Expr) (xs : List Value) :
    let r := bindAll env t xs
    modelJob c (.eval env t (xs.map .app)) = modelJob c (.eval r.1 r.2.1 (r.2.2.map .app)) := by
  have run (e : List Value) (t : Expr) (zs : Stack) :
      modelJob c (.eval e t zs) = zs.foldl (foldFrame c) (c.eval e t) := by
    funext s; exact (replay_correct c zs _ s).symm
  fun_induction bindAll env t xs with
  | case1 env a body x xs ih =>
    obtain ⟨v, value⟩ := function env a body
    refine Eq.trans ?_ ih
    rw [run, run, List.map_cons, List.foldl_cons]
    congr 1
    funext s
    simp only [foldFrame, continueWith, value, apply]
  | case2 => rfl

end Tautic.Control.Rust.Caller
