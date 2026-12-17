import Std

/- Control instructions shared by the Scala backend and Lean interpreter.
   A job specifies the exact next evaluation and the spine still to replay.
   V and T are parameters: equality includes the captured values, body,
   and all pending eliminations, not just a predicate on the result. -/
namespace Tautic.Control

inductive Frame (V M : Type) where
  | app (x : V)
  | cases (payload : M)
  deriving Repr

inductive Guard where
  | pureApps
  | constructor
  | both (x y : Guard)

inductive Bindings where
  | argument
  | fresh
  | fields
  | selves

inductive Plan where
  | blocked
  | enter (bindings : Bindings)
  | replay (bindings : Bindings)
  | branch (test : Guard) (yes no : Plan)

def beta : Plan := .enter .argument
def openMany : Plan := .enter .fresh
def iota : Plan := .enter .fields
def unfoldBlock : Plan :=
  .branch (.both .pureApps .constructor) (.replay .selves) .blocked

variable {V T M : Type}

structure Input (V T M : Type) where
  captured : List V
  body : T
  argument : V
  depth : Nat
  count : Nat
  fresh : Nat → V
  parameters : Nat
  arguments : List V
  self : Nat → V
  decreasing : Nat
  isCtor : V → Bool
  spine : List (Frame V M)
  blocked : V

inductive Job (V T M : Type) where
  | result (v : V)
  | eval (env : List V) (term : T) (pending : List (Frame V M))

def isApp : Frame V M → Bool
  | .app _ => true
  | .cases _ => false

def test (a : Input V T M) : Guard → Bool
  | .pureApps => a.spine.all isApp
  | .constructor =>
    match a.spine[a.decreasing]? with
    | some (.app x) => a.isCtor x
    | _ => false
  | .both x y => test a x && test a y

def binders (a : Input V T M) : Bindings → List V
  | .argument => a.argument :: a.captured
  | .fresh => (List.range a.count).foldl (fun e i => a.fresh (a.depth+i) :: e) a.captured
  | .fields => (a.arguments.drop a.parameters).foldl (fun e x => x :: e) a.captured
  | .selves => (List.range a.count).foldl (fun e i => a.self i :: e) a.captured

def execute (a : Input V T M) : Plan → Job V T M
  | .blocked => .result a.blocked
  | .enter b => .eval (binders a b) a.body []
  | .replay b => .eval (binders a b) a.body a.spine
  | .branch g p q => if test a g then execute a p else execute a q

-- Independent specification: collect all arguments or reject the entire
-- stack on seeing a match. Select the structural argument *in that list*.
def arguments : List (Frame V M) → Option (List V)
  | [] => some []
  | .app x :: xs => (arguments xs).map (x :: ·)
  | .cases _ :: _ => none

def ready (xs : List (Frame V M)) (k : Nat) (ctor : V → Bool) :=
  (arguments xs).any fun vs => vs[k]?.any ctor

theorem guard_eq (xs : List (Frame V M)) (k : Nat) (ctor : V → Bool) :
    (xs.all isApp && (match xs[k]? with
      | some (.app x) => ctor x
      | _ => false)) = ready xs k ctor := by
  have all (ys : List (Frame V M)) : ys.all isApp = (arguments ys).isSome := by
    induction ys with
    | nil => rfl
    | cons x ys ih => cases x <;> simp [arguments, isApp, ih]
  induction xs generalizing k with
  | nil => simp [ready, arguments]
  | cons x xs ih =>
    cases x with
    | cases => simp [ready, arguments, isApp]
    | app x =>
      cases k with
      | zero => cases e : arguments xs <;> simp [ready, arguments, isApp, all xs, e]
      | succ k =>
        simp only [List.all_cons, isApp, Bool.true_and, List.getElem?_cons_succ, ih]
        cases e : arguments xs <;> simp [ready, arguments, e]

theorem prepend (f : Nat → V) (n : Nat) (e : List V) :
    (List.range n).foldl (fun acc j => f j :: acc) e =
      ((List.range n).map f).reverse ++ e := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih]

theorem beta_eq (a : Input V T M) :
    execute a beta = .eval (a.argument :: a.captured) a.body [] := rfl

theorem open_eq (a : Input V T M) :
    execute a openMany =
      .eval (((List.range a.count).map (fun i => a.fresh (a.depth+i))).reverse ++ a.captured)
        a.body [] := by
  simp only [openMany, execute, binders, prepend]

theorem iota_eq (a : Input V T M) :
    execute a iota =
      .eval ((a.arguments.drop a.parameters).reverse ++ a.captured) a.body [] := by
  have h (xs : List V) (e : List V) :
      xs.foldl (fun acc x => x :: acc) e = xs.reverse ++ e := by
    induction xs generalizing e with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp [iota, execute, binders, h]

def contract (a : Input V T M) : Job V T M :=
  if ready a.spine a.decreasing a.isCtor then
    .eval (((List.range a.count).map a.self).reverse ++ a.captured) a.body a.spine
  else .result a.blocked

theorem unfold_eq (a : Input V T M) : execute a unfoldBlock = contract a := by
  simp only [unfoldBlock, execute, test, guard_eq, contract, binders, prepend]

end Tautic.Control
