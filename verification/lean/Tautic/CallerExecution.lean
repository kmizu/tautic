import Tautic.CallerExtraction

namespace Tautic.Control.Caller
open Recursive

-- The input is BEFORE building closures or selecting a branch. A definition
-- is paired with the result of evaluating its type, never with its body.
inductive Site where
  | lam (domain : Value) (body : Expr) (env : List Value) (arg : Value)
  | fix (j : Nat) (ty : Value) (body : Expr) (env : List Value) (es : Stack) (arg : Value)
  | mutual (ds : List (Definition × Value)) (i : Nat) (env : List Value) (es : Stack) (arg : Value)
  | cases (db : Registry) (f : String) (ps : List Value) (m : Value) (bs : List MatchBranch)
      (env : List Value) (actual name : String) (args : List Value)

def Site.source (next : Engine) (s : Site) : Step Value := do
  tick
  let hooks := Scala.target next
  match s with
  | .lam _ b c x => invoke (hooks .applyClosure (betaCall (closeBody.read (c,b)) x))
  | .fix j a b c es x => invoke (hooks .applyRecursive (fixCall j a (closeBody.read (c,b)) es x))
  | .mutual ds i c es x =>
    let some call := mutualCall (captureMembers c ds) i es x | throw .badSelector
    invoke (hooks .applyRecursive call)
  | .cases db f ps _ bs c actual name args =>
    match branchCall db f ps (captureBranches c bs) actual name args with
    | .error e => throw e
    | .ok call => invoke (hooks .applyBranch call)

-- Independent projection to the EXISTING dispatcher. In particular no
-- preselected branch, body, captures or recursive index is passed to it.
def Site.observe (s : Site) (calls : Engine) : Run Value Failure Nat :=
  match s with
  | .lam a b c x => calls.apply (.binder false a b c) x
  | .fix j a b c es x => calls.apply (.block false 0 [(j,a,b)] c es) x
  | .mutual ds i c es x => calls.apply (.block true i (ds.map eraseDef) c es) x
  | .cases db f ps m bs c actual name args =>
    calls.cases (.ctor actual name args) (payload db f ps m bs c)

theorem Site.correct (next : Engine) (s : Site) :
    (s.source next).run = s.observe (dispatch next (model next)) := by
  cases s with
  | lam => simp only [source, Scala.target_eq, handler_correct]; rfl
  | fix j a b c es x =>
    have eq := Option.some.inj (fix_correct j a b c es x)
    simp only [source, Scala.target_eq, handler_correct, model, specification, eq]
    rfl
  | «mutual» ds i c es x =>
    simp only [source, Scala.target_eq, handler_correct, mutual_correct, blockSpec, observe,
      dispatch, applyStep]
    cases (ds.map eraseDef)[i]? <;> rfl
  | cases db f ps m bs c actual name args =>
    simp only [source, Scala.target_eq, handler_correct, branch_correct db f ps m, observe,
      dispatch, caseStep, branchSpec, payload]
    cases (actual != f) <;>
      cases (bs.map eraseBranch).find? (fun b => b.1 == name) <;> rfl

-- Raw term constructors at the other end of evaluation. These expressions
-- produce the closures from which the above sites read their arguments.
def capturedCase (db : Registry) (f : String) (ps : List Value) (m : Value)
    (bs : List MatchBranch) (c : List Value) : Data :=
  ⟨f,parameterCount.read (db,f,ps),ps,m,
    (captureBranches c bs).map fun b => (b.constructorName, arity.read b, b.bodyTerm),c⟩

theorem captured_correct (db f ps m bs c) :
    capturedCase db f ps m bs c = payload db f ps m bs c := by
  simp only [capturedCase, payload, parameter_correct, captureBranches, List.map_map]
  rfl

def evalGroup (go : Expr → Step Value) (c : List Value) (ds : List Definition) :=
  ds.mapM fun d => do
    let ty ← go ((Path.field .here Field.ty).read d)
    pure (memberCapture.read (d,ty,c))

theorem mapM_project {α β γ : Type} (f : α → Step β) (g : β → γ) (xs : List α) :
    (do let ys ← xs.mapM f; pure (ys.map g) : Step (List γ)) =
    xs.mapM (fun x => do let y ← f x; pure (g y)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.mapM_cons, bind_assoc, pure_bind, List.map_cons]
    simp only [← ih, bind_assoc, pure_bind]

def eraseDefinition (d : Definition) := (d.recArgIdx,d.ty,d.body)

theorem group_correct (go : Expr → Step Value) (c ds) :
    (do let ms ← evalGroup go c ds; pure (ms.map eraseMember) : Step Defs) =
    (ds.map eraseDefinition).mapM (fun d => do
      let ty ← go d.2.1
      pure (d.1,ty,d.2.2)) := by
  unfold evalGroup
  rw [mapM_project, List.mapM_map]
  simp only [bind_assoc, pure_bind]
  rfl

inductive Creation where
  | binder (p : Bool) (a b : Expr)
  | fix (j : Nat) (a b : Expr)
  | mutual (ds : List Definition) (i : Nat)
  | matchE (db : Registry) (f : String) (ps : List Expr) (m v : Expr) (bs : List MatchBranch)

def Creation.erase : Creation → Expr
  | .binder p a b => .binder p a b
  | .fix j a b => .block false 0 [(j,a,b)]
  | .mutual ds i => .block true i (ds.map eraseDefinition)
  | .matchE db f ps m v bs => .matchE f (parameters db f ps) ps m v (bs.map eraseBranch)

def Creation.source (next : Engine) (c : List Value) (t : Creation) : Step Value := do
  tick
  let go := fun a => invoke (next.eval c a)
  match t with
  | .binder p a b =>
    let body := closeBody.read (c,b)
    return .binder p (← go a) body.bodyTerm body.capturedEnv
  | .fix j a b =>
    let body := closeBody.read (c,b)
    return .block false 0 [(j, ← go a,body.bodyTerm)] body.capturedEnv []
  | .mutual ds i =>
    let group ← evalGroup go c ds
    return .block true i (group.map eraseMember) c []
  | .matchE db f ps m v bs =>
    let args ← ps.mapM go
    let motive ← go m
    let scrut ← go v
    invoke (next.cases scrut (capturedCase db f args motive bs c))

theorem preserve_length {α β γ : Type} (xs : List α) (f : α → Step β) (g h : List β → Step γ)
    (eq : ∀ ys, ys.length = xs.length → g ys = h ys) :
    (xs.mapM f >>= g) = (xs.mapM f >>= h) := by
  induction xs generalizing g h with
  | nil => simp [eq [] rfl]
  | cons a xs ih =>
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    congr 1
    funext y
    apply ih
    intro ys e
    exact eq _ (by simp [e])

theorem Creation.correct (next : Engine) (c) (t : Creation) :
    t.source next c = evalStep next c t.erase := by
  cases t with
  | binder => rfl
  | fix =>
    simp only [source, erase, evalStep, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
    rfl
  | «mutual» ds i =>
    simp only [source, erase, evalStep, ← group_correct (fun a => invoke (next.eval c a)) c ds, bind_assoc, pure_bind]
  | matchE db f ps m v bs =>
    simp only [source, erase, evalStep, captured_correct, payload]
    congr 1
    funext u
    apply preserve_length
    intro ys e
    unfold parameters
    rw [e]

end Tautic.Control.Caller
