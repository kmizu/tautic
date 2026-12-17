import Tautic.Execution

namespace Tautic.Control.Recursive
open Tautic.Control

-- Binder names are erased. Family and constructor names are retained.
-- A single fix is a block of length one with the mutual flag off.
inductive Expr where
  | atom (tag : Nat)
  | var (i : Nat)
  | ind (f : String)
  | ctor (f c : String)
  | binder (isPi : Bool) (a body : Expr)
  | app (f x : Expr)
  | letE (x b : Expr)
  | matchE (f : String) (numParams : Nat) (params : List Expr)
      (motive scrutinee : Expr) (branches : List (String × Nat × Expr))
  | block (isMutual : Bool) (selected : Nat) (defs : List (Nat × Expr × Expr))
  deriving Inhabited

structure Case (V : Type) where
  family : String
  numParams : Nat
  params : List V
  motive : V
  branches : List (String × Nat × Expr)
  captured : List V

inductive Value where
  | atom (tag : Nat)
  | ind (f : String) (xs : List Value)
  | ctor (f c : String) (xs : List Value)
  | binder (isPi : Bool) (a : Value) (body : Expr) (captured : List Value)
  | level (i : Int) (stack : List (Frame Value (Case Value)))
  | block (isMutual : Bool) (selected : Nat) (defs : List (Nat × Value × Expr))
      (captured : List Value) (stack : List (Frame Value (Case Value)))
  deriving Inhabited

abbrev Data := Case Value
abbrev Stack := List (Frame Value Data)

inductive Failure where
  | exhausted | notFunction | notData | missingBranch | badSelector
  deriving DecidableEq

abbrev Engine := Calls Value Expr Data Failure Nat
abbrev Hooks := Handler Value Expr Data Failure Nat
abbrev Step := ExceptT Failure (StateT Nat Option)

def invoke {α} (f : Run α Failure Nat) : Step α := f
def tick : Step Unit := do
  let n ← get
  set (n-1)
  if n ≤ 1 then throw .exhausted

def isCtor : Value → Bool
  | .ctor .. => true
  | _ => false

def fresh (i : Nat) := Value.level i []

def input (c : List Value) (t : Expr) : Input Value Expr Data :=
  ⟨c, t, default, 0, 0, fresh, 0, [], fresh, 0, isCtor, [], default⟩

def evalStep (next : Engine) (e : List Value) (t : Expr) : Step Value := do
  tick
  let go := fun t => invoke (next.eval e t)
  match t with
  | .atom i => return .atom i
  | .var i =>
    let some x := e[i]? | return .level (.negSucc i) []
    return x
  | .ind f => return .ind f []
  | .ctor f c => return .ctor f c []
  | .binder p a b => return .binder p (← go a) b e
  | .app f x =>
    let v ← go f
    let u ← go x
    invoke (next.apply v u)
  | .letE x b =>
    let a ← go x
    invoke (next.eval (a :: e) b)
  | .matchE f count ps motive scrut bs =>
    let args ← ps.mapM go
    let m ← go motive
    let v ← go scrut
    invoke (next.cases v ⟨f, count, args, m, bs, e⟩)
  | .block mutFlag i ds =>
    let group ← ds.mapM fun (j, a, b) => do
      let ty ← go a
      pure (j, ty, b)
    return .block mutFlag i group e []

def applyStep (hooks : Hooks) (v x : Value) : Step Value := do
  tick
  match v with
  | .binder false _ b c => invoke (hooks .applyClosure { input c b with argument := x })
  | .ind f xs => return .ind f (xs ++ [x])
  | .ctor f c xs => return .ctor f c (xs ++ [x])
  | .level l es => return .level l (es ++ [.app x])
  | .block flag i ds c es =>
    let some (j, _, body) := ds[i]? | throw .badSelector
    let stack := es ++ [.app x]
    invoke (hooks .applyRecursive { input c body with
      spine := stack, decreasing := j, count := ds.length,
      self := fun k => .block flag k ds c [],
      blocked := .block flag i ds c stack })
  | _ => throw .notFunction

def caseStep (hooks : Hooks) (v : Value) (p : Data) : Step Value := do
  tick
  match v with
  | .ctor f c xs =>
    if f != p.family then throw .notData
    let some (_, _, body) := p.branches.find? (fun b => b.1 == c) | throw .missingBranch
    invoke (hooks .applyBranch { input p.captured body with
      parameters := p.numParams, arguments := xs })
  | .level l es => return .level l (es ++ [.cases p])
  | .block flag i ds c es => return .block flag i ds c (es ++ [.cases p])
  | _ => throw .notData

def dispatch (next : Engine) (hooks : Hooks) : Engine :=
  ⟨fun e t => (evalStep next e t).run,
   fun f x => (applyStep hooks f x).run,
   fun x p => (caseStep hooks x p).run⟩

theorem evaluation (d fuel : Nat) (env : List Value) (t : Expr) :
    (iterate dispatch generated d).eval env t fuel =
    (iterate dispatch model d).eval env t fuel := by
  rw [recursive_execution]

theorem application (d fuel : Nat) (f x : Value) :
    (iterate dispatch generated d).apply f x fuel =
    (iterate dispatch model d).apply f x fuel := by
  rw [recursive_execution]
end Tautic.Control.Recursive
