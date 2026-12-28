import Tautic.Execution

/- The first-order fragment of Rust used by rust/kernel/src/control.rs.
   A scope is a linked list, so entering a body is a loop that binds one
   value after the other. The kernel applies a function to all arguments
   that wait on its stack at once. So the test that unfolds a recursive
   function sees two lists: the eliminators that a value already has, and
   the new arguments. -/
namespace Tautic.Control.Rust
variable {V T M E S : Type}

inductive Range where
  | count | dropped

inductive Item where
  | level | field | member

inductive ScopeExpr where
  | bindArgument
  | loop (range : Range) (item : Item)

inductive Test where
  | arrived
  | constructor
  | onlyArguments
  | andThen (left right : Test)

def indices (a : Input V T M) : Range → List Nat
  | .count => List.range a.count
  | .dropped => List.range' a.parameters (a.arguments.length - a.parameters)

-- Out of bounds the program stops. The indices above never are.
def item (a : Input V T M) : Item → Nat → Option V
  | .level, i => some (a.fresh (a.depth + i))
  | .field, i => a.arguments[i]?
  | .member, i => some (a.self i)

def scope (a : Input V T M) : ScopeExpr → Option (List V)
  | .bindArgument => some (a.argument :: a.captured)
  | .loop r x => (indices a r).foldlM (fun e i => (item a x i).map (· :: e)) a.captured

def lowerScope : Bindings → ScopeExpr
  | .argument => .bindArgument
  | .fresh => .loop .count .level
  | .fields => .loop .dropped .field
  | .selves => .loop .count .member

theorem total_loop (f : Nat → V) (xs : List Nat) (e : List V) :
    xs.foldlM (fun e i => (some (f i)).map (· :: e)) e = some (xs.foldl (fun e i => f i :: e) e) := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem field_loop (xs : List V) (k : Nat) (e : List V) :
    (List.range' k (xs.length - k)).foldlM (fun e i => (xs[i]?).map (· :: e)) e =
      some ((xs.drop k).foldl (fun e x => x :: e) e) := by
  generalize h : xs.length - k = n
  induction n generalizing k e with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    have small : k < xs.length := by omega
    rw [List.range'_succ, List.foldlM_cons, List.getElem?_eq_getElem small, List.drop_eq_getElem_cons small]
    exact ih (k+1) _ (by omega)

theorem lower_scope (a : Input V T M) (b) : scope a (lowerScope b) = some (binders a b) := by
  cases b with
  | argument => rfl
  | fresh => exact total_loop _ _ _
  | fields => exact field_loop _ _ _
  | selves => exact total_loop _ _ _

/-- Short-circuit tests on the old eliminators `old` and the new arguments `new`. -/
def condition (old : List (Frame V M)) (new : List V) (k : Nat) (ctor : V → Bool) : Test → Bool
  | .arrived => decide (old.length ≤ k ∧ k < old.length + new.length)
  | .constructor => new[k - old.length]?.any ctor
  | .onlyArguments => old.all isApp
  | .andThen l r => if condition old new k ctor l then condition old new k ctor r else false

def lowerTest : Guard → Test
  | .pureApps => .onlyArguments
  | .constructor => .andThen .arrived .constructor
  | .both g h => .andThen (lowerTest h) (lowerTest g)

def unfolds : Test := lowerTest (.both .pureApps .constructor)

theorem all_arguments (xs : List (Frame V M)) : xs.all isApp = (arguments xs).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [arguments, isApp, ih]

theorem ready_iff (xs : List (Frame V M)) (k : Nat) (ctor : V → Bool) :
    ready xs k ctor = (xs.all isApp && (match xs[k]? with | some (.app x) => ctor x | _ => false)) :=
  (guard_eq xs k ctor).symm

/- The kernel never looks at an old decreasing argument again. That is right
   because a value whose old arguments were enough would be unfolded already. -/
theorem lower_unfolds (old : List (Frame V M)) (new : List V) (k : Nat) (ctor : V → Bool)
    (blocked : ready old k ctor = false) :
    condition old new k ctor unfolds = ready (old ++ new.map .app) k ctor := by
  have news : (new.map (Frame.app (M := M))).all isApp = true := by simp [isApp]
  rw [ready_iff] at blocked ⊢
  rw [List.all_append, news, Bool.and_true]
  simp only [unfolds, lowerTest, condition]
  by_cases early : k < old.length
  · rw [List.getElem?_append_left early, blocked]
    simp [show ¬ old.length ≤ k by omega]
  · rw [List.getElem?_append_right (by omega), List.getElem?_map]
    by_cases late : k < old.length + new.length
    · rw [List.getElem?_eq_getElem (by omega : k - old.length < new.length)]
      simp only [Option.any_some, Option.map_some, show old.length ≤ k by omega, late, and_self,
        decide_true, ↓reduceIte]
      cases ctor new[k - old.length] <;> simp
    · rw [List.getElem?_eq_none (by omega : new.length ≤ k - old.length)]
      simp [late]

/-- What the kernel does with the function `a`, whose spine has `new` as its last arguments. -/
def unfoldJob (a : Input V T M) (old : List (Frame V M)) (new : List V) : Option (Job V T M) :=
  if condition old new a.decreasing a.isCtor unfolds then
    (scope a (lowerScope .selves)).map (.eval · a.body (old ++ new.map .app))
  else some (.result a.blocked)

theorem unfold_job (a : Input V T M) (old : List (Frame V M)) (new : List V)
    (spine : a.spine = old ++ new.map .app) (blocked : ready old a.decreasing a.isCtor = false) :
    unfoldJob a old new = some (specification .applyRecursive a) := by
  unfold unfoldJob
  rw [lower_unfolds _ _ _ _ blocked, lower_scope, ← spine]
  simp only [specification, contract, binders, prepend]
  split <;> rfl

/-- Entering a body, for the other three actions. -/
def enterJob (a : Input V T M) (b : Bindings) : Option (Job V T M) :=
  (scope a (lowerScope b)).map (.eval · a.body [])

theorem enter_job (a : Input V T M) :
    enterJob a .argument = some (specification .applyClosure a) ∧
    enterJob a .fresh = some (specification .openClosure a) ∧
    enterJob a .fields = some (specification .applyBranch a) := by
  simp only [enterJob, lower_scope, Option.map_some, ← job_correct]
  exact ⟨rfl, rfl, rfl⟩

/- All arguments at once give what one after the other gives. The function is
   unfolded for the shortest list of arguments that is enough, and the rest is
   applied to the result. Before that it only collects them. -/
theorem split_run (c : Calls V T M E S) (env : List V) (t : T) (xs ys : List (Frame V M)) :
    modelJob c (.eval env t (xs ++ ys)) = ys.foldl (foldFrame c) (modelJob c (.eval env t xs)) := by
  funext s
  have run (zs : List (Frame V M)) :
      modelJob c (.eval env t zs) = zs.foldl (foldFrame c) (c.eval env t) := by
    funext s; exact (replay_correct c zs _ s).symm
  rw [run, run, List.foldl_append]

theorem batch (old : List (Frame V M)) (new : List V) (k : Nat) (ctor : V → Bool)
    (blocked : ready old k ctor = false) (enough : ready (old ++ new.map .app) k ctor = true) :
    ∃ first rest, new = first ++ rest ∧ ready (old ++ first.map .app) k ctor = true ∧
      ∀ n < first.length, ready (old ++ (first.take n).map .app) k ctor = false := by
  rw [ready_iff, Bool.and_eq_true] at enough
  obtain ⟨pure, found⟩ := enough
  have oldPure : old.all isApp = true := by rw [List.all_append, Bool.and_eq_true] at pure; exact pure.1
  have pureAll (xs : List V) : (old ++ xs.map (Frame.app (M := M))).all isApp = true := by
    rw [List.all_append, oldPure]; simp [isApp]
  have late : old.length ≤ k := by
    apply Decidable.byContradiction; intro h
    rw [List.getElem?_append_left (by omega)] at found
    rw [ready_iff, oldPure, Bool.true_and] at blocked
    exact absurd (blocked.symm.trans found) (by decide)
  have inside : k - old.length < new.length := by
    apply Decidable.byContradiction; intro h
    rw [List.getElem?_eq_none (by simp; omega)] at found
    cases found
  refine ⟨new.take (k - old.length + 1), new.drop (k - old.length + 1), (List.take_append_drop _ _).symm, ?_, ?_⟩
  · rw [ready_iff, pureAll, Bool.true_and, ← found]
    rw [List.getElem?_append_right late, List.getElem?_append_right late, List.getElem?_map,
      List.getElem?_map, List.getElem?_take_of_lt (by omega)]
  · intro n h
    rw [List.length_take] at h
    rw [ready_iff, List.getElem?_eq_none (by simp; omega)]
    simp

def printRange : Range → String
  | .count => "0..count"
  | .dropped => "parameters..arguments.len as usize"

def printItem : Item → String
  | .level => "self.heap.var(depth + i)"
  | .field => "self.heap.arg(arguments, i)"
  | .member => "self.member(head, i)"

def printScope : ScopeExpr → String
  | .bindArgument => "        self.heap.bind(captured, argument)\n"
  | .loop r x =>
    "        let mut scope = captured;\n        for i in " ++ printRange r ++ " {\n" ++
    "            let value = " ++ printItem x ++ ";\n            scope = self.heap.bind(scope, value);\n" ++
    "        }\n        scope\n"

def printTest : Test → String
  | .arrived => "(old..old + self.heap.stack.len() - next).contains(&decreasing)"
  | .constructor => "self.force(self.heap.stack[next + decreasing - old])?.1.tag == V::Ctor"
  | .onlyArguments => "self.heap.args(head).all(|e| self.heap.cell(e).tag != V::Match)"
  | .andThen x y => printTest x ++ "\n            && " ++ printTest y

def method (comment name args result body : String) :=
  "    /// " ++ comment ++ "\n    #[inline]\n    pub(crate) fn " ++ name ++ "(&mut self, " ++ args ++ ") -> " ++
    result ++ " {\n" ++ body ++ "    }\n"

def enter (comment name args : String) (b : Bindings) :=
  method comment name ("captured: Scope, " ++ args) "Scope" (printScope (lowerScope b))

def source : String :=
  "//! The scopes in which bodies are evaluated, and when a recursive function is unfolded.\n\n" ++
  "// Generated from verification/lean/Tautic/RustControl.lean by Generate.lean. Do not change it by hand.\n\n" ++
  "use crate::eval::{Cell, Scope, V, Val};\nuse crate::{Kernel, Res};\n\nimpl Kernel {\n" ++
  String.intercalate "\n" [
    enter "For the body of a function." "enter_argument" "argument: Val" .argument,
    enter "For a body under `count` new variables." "enter_fresh" "depth: u32, count: u32" .fresh,
    enter "For the branch that takes the arguments of a constructor after its parameters." "enter_fields"
      "arguments: Cell, parameters: usize" .fields,
    enter "For the body of a function of the group at the head of `head`." "enter_selves" "head: Cell, count: u32" .selves,
    method "Whether the arguments from `next` on the stack are enough to unfold `head`, which was not unfolded before."
      "unfolds" "head: Cell, decreasing: usize, next: usize" "Res<bool>"
      ("        let old = head.len as usize;\n        Ok(" ++ printTest unfolds ++ ")\n")
  ] ++ "}\n"

end Tautic.Control.Rust
