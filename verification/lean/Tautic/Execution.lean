import Tautic.Control

namespace Tautic.Control
variable {V T M E S : Type}

inductive Action where
  | applyClosure | openClosure | applyBranch | applyRecursive
  deriving DecidableEq

def program : Action → Plan
  | .applyClosure => beta
  | .openClosure => openMany
  | .applyBranch => iota
  | .applyRecursive => unfoldBlock

def specification (op : Action) (a : Input V T M) : Job V T M :=
  match op with
  | .applyClosure => .eval (a.argument :: a.captured) a.body []
  | .openClosure =>
    .eval (((List.range a.count).map fun i => a.fresh (a.depth+i)).reverse ++ a.captured)
      a.body []
  | .applyBranch => .eval ((a.arguments.drop a.parameters).reverse ++ a.captured) a.body []
  | .applyRecursive => contract a

theorem job_correct (op : Action) (a : Input V T M) :
    execute a (program op) = specification op a := by
  cases op
  · exact beta_eq _
  · exact open_eq _
  · exact iota_eq _
  · exact unfold_eq _

-- S is the threaded state (in particular remaining fuel). Errors preserve
-- the state at the failing step. An outer none denotes a depth cutoff.
abbrev Answer (V E S : Type) := Option (Except E V × S)
abbrev Run (V E S : Type) := S → Answer V E S

structure Calls (V T M E S : Type) where
  eval : List V → T → Run V E S
  apply : V → V → Run V E S
  cases : V → M → Run V E S

def continueWith (x : Run V E S) (f : V → Run V E S) : Run V E S := fun s =>
  match x s with
  | none => none
  | some (.error e, s') => some (.error e, s')
  | some (.ok v, s') => f v s'

def foldFrame (c : Calls V T M E S) (acc : Run V E S) : Frame V M → Run V E S
  | .app x => continueWith acc fun v => c.apply v x
  | .cases p => continueWith acc fun v => c.cases v p

def scalaJob (c : Calls V T M E S) : Job V T M → Run V E S
  | .result v => fun s => some (.ok v, s)
  | .eval e t frames => frames.foldl (foldFrame c) (c.eval e t)

-- Independent, left-to-right small steps consume the first pending frame.
def resume (c : Calls V T M E S) : List (Frame V M) → Answer V E S → Answer V E S
  | [], r => r
  | _ :: _, none => none
  | _ :: _, some (.error err, s) => some (.error err, s)
  | .app x :: rest, some (.ok v, s) => resume c rest (c.apply v x s)
  | .cases p :: rest, some (.ok v, s) => resume c rest (c.cases v p s)

def modelJob (c : Calls V T M E S) : Job V T M → Run V E S
  | .result v => fun s => some (.ok v, s)
  | .eval e t frames => fun s => resume c frames (c.eval e t s)

theorem replay_correct (c : Calls V T M E S) (xs : List (Frame V M)) (r : Run V E S) (s : S) :
    xs.foldl (foldFrame c) r s = resume c xs (r s) := by
  induction xs generalizing r with
  | nil => rfl
  | cons f xs ih =>
    rw [List.foldl_cons, ih]
    cases f <;> simp only [foldFrame, continueWith]
    all_goals
      cases r s with
      | none => cases xs with
        | nil => rfl
        | cons x _ => cases x <;> rfl
      | some p =>
        rcases p with ⟨_|_,s'⟩
        · cases xs with
          | nil => rfl
          | cons x _ => cases x <;> rfl
        · rfl

abbrev Handler (V T M E S : Type) := Action → Input V T M → Run V E S

def generated (c : Calls V T M E S) : Handler V T M E S :=
  fun op a => scalaJob c (execute a (program op))

def model (c : Calls V T M E S) : Handler V T M E S :=
  fun op a => modelJob c (specification op a)

theorem handler_correct (c : Calls V T M E S) : generated c = model c := by
  funext op a s
  unfold generated model
  rw [job_correct]
  cases specification op a with
  | result => rfl
  | eval => exact replay_correct _ _ _ _

-- Open recursion: the dispatcher can call the next approximant on any
-- subproblem, including re-entering the same block at a different member.
abbrev Dispatcher (V T M E S : Type) :=
  Calls V T M E S → Handler V T M E S → Calls V T M E S

def iterate (dispatch : Dispatcher V T M E S)
    (control : Calls V T M E S → Handler V T M E S) : Nat → Calls V T M E S
  | 0 => ⟨fun _ _ _ => none, fun _ _ _ => none, fun _ _ _ => none⟩
  | n+1 =>
    let next := iterate dispatch control n
    dispatch next (control next)

theorem recursive_execution (dispatch : Dispatcher V T M E S) (n : Nat) :
    iterate dispatch generated n = iterate dispatch model n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih, handler_correct]

theorem recursive_observation (dispatch : Dispatcher V T M E S)
    (observe : Calls V T M E S → Answer V E S) :
    (fun n => observe (iterate dispatch generated n)) =
    (fun n => observe (iterate dispatch model n)) := by
  funext n
  rw [recursive_execution]

end Tautic.Control
