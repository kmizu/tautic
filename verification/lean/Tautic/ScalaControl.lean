import Tautic.Execution

/- First-order fragment of the control flow in the Scala kernel, whose
   results are the reference for programs. The target syntax has
   ordinary eager method calls, short-circuit tests and folds, not jobs.
   Its semantics retains the evaluation order of arguments to applySpine. -/
namespace Tautic.Control.Scala
variable {V T M E S : Type}

inductive IndexValue where
  | level | member

inductive EnvExpr where
  | consArgument
  | foldRange (item : IndexValue)
  | foldDropped

inductive Test where
  | forallApp
  | liftExistsCtor
  | andThen (left right : Test)

inductive Expr where
  | neutral
  | evaluate (env : EnvExpr)
  | applySpine (first : Expr)
  | ite (test : Test) (yes no : Expr)

def locals (a : Input V T M) : EnvExpr → List V
  | .consArgument => a.argument :: a.captured
  | .foldRange item => (List.range a.count).foldl (fun e i =>
      let v := match item with
        | .level => a.fresh (a.depth + i)
        | .member => a.self i
      v :: e) a.captured
  | .foldDropped => (a.arguments.drop a.parameters).foldl (fun e x => x :: e) a.captured

def condition (a : Input V T M) : Test → Bool
  | .forallApp => a.spine.all (fun x => match x with | .app _ => true | _ => false)
  | .liftExistsCtor => a.spine[a.decreasing]?.any fun x =>
    match x with | .app v => a.isCtor v | _ => false
  | .andThen l r => if condition a l then condition a r else false

def interpret (c : Calls V T M E S) (a : Input V T M) : Expr → Run V E S
  | .neutral => fun s => some (.ok a.blocked, s)
  | .evaluate e => c.eval (locals a e) a.body
  | .applySpine f => a.spine.foldl (foldFrame c) (interpret c a f)
  | .ite g p q => if condition a g then interpret c a p else interpret c a q

def lowerEnv : Bindings → EnvExpr
  | .argument => .consArgument
  | .fresh => .foldRange .level
  | .fields => .foldDropped
  | .selves => .foldRange .member

def lowerTest : Guard → Test
  | .pureApps => .forallApp
  | .constructor => .liftExistsCtor
  | .both g h => .andThen (lowerTest g) (lowerTest h)

def lower : Plan → Expr
  | .blocked => .neutral
  | .enter b => .evaluate (lowerEnv b)
  | .replay b => .applySpine (.evaluate (lowerEnv b))
  | .branch g p q => .ite (lowerTest g) (lower p) (lower q)

theorem lower_env (a : Input V T M) (b) : locals a (lowerEnv b) = binders a b := by
  cases b <;> rfl

theorem lower_test (a : Input V T M) (g) : condition a (lowerTest g) = test a g := by
  induction g with
  | pureApps =>
    simp only [lowerTest, condition, test]
    congr 1; funext x; cases x <;> rfl
  | constructor =>
    simp only [condition, lowerTest, test]
    cases a.spine[a.decreasing]? with
    | none => rfl
    | some x => cases x <;> rfl
  | both g h i j =>
    simp only [lowerTest, condition, i, j, test]
    cases test a g <;> rfl

theorem lower_correct (c : Calls V T M E S) (a : Input V T M) (p) :
    interpret c a (lower p) = scalaJob c (execute a p) := by
  induction p with
  | blocked => rfl
  | enter b | replay b => simp [interpret, lower, lower_env, execute, scalaJob]
  | branch g p q i j =>
    simp only [interpret, lower, lower_test, execute, i, j]
    split <;> rfl

def target (c : Calls V T M E S) : Handler V T M E S :=
  fun op a => interpret c a (lower (program op))

theorem target_eq : @target V T M E S = generated := by
  funext c op a
  exact lower_correct c a _

theorem all_calls (dispatch : Dispatcher V T M E S) (n : Nat) :
    iterate dispatch target n = iterate dispatch model n := by
  rw [target_eq, recursive_execution]

def printTest : Test → String
  | .forallApp => "spine.forall { case Eliminator.EApp(_) => true; case _ => false }"
  | .liftExistsCtor =>
    "spine.lift(decreasing).exists { case Eliminator.EApp(Value.VCtor(_, _, _)) => true; case _ => false }"
  | .andThen x y => "(" ++ printTest x ++ " &&\n        " ++ printTest y ++ ")"

def printEnv : EnvExpr → String
  | .consArgument => "argument :: captured"
  | .foldRange .level =>
    "(0 until count).foldLeft(captured) { (env, i) =>\n      Value.VNeutral(NeutralHead.NVar(depth + i), Nil) :: env\n    }"
  | .foldDropped => "arguments.drop(parameters).foldLeft(captured)((env, x) => x :: env)"
  | .foldRange .member => "(0 until count).foldLeft(captured)((env, i) => self(i) :: env)"

def render : Expr → String
  | .neutral => "Value.VNeutral(head, spine)"
  | .evaluate b => "NbE.evaluate(kernelEnv, " ++ printEnv b ++ ", body, fuel)"
  | .applySpine p => "NbE.applySpine(kernelEnv,\n        " ++ render p ++ ",\n        spine, fuel)"
  | .ite g p q => "if (" ++ printTest g ++ ") {\n      " ++ render p ++ "\n    } else " ++ render q

def method (name args : String) (op : Action) :=
  "  def " ++ name ++ "(kernelEnv: KernelEnv, captured: List[Value], body: Term,\n" ++
  "      " ++ args ++ ", fuel: NbE.Fuel): Value =\n    " ++ render (lower (program op)) ++ "\n"

def source : String :=
  "package tautic.kernel\n\n// Generated from Tautic/Control.lean by Generate.lean.\n" ++
  "private[kernel] object LeanControl {\n" ++ String.intercalate "\n" [
    method "beta" "argument: Value" .applyClosure,
    method "openMany" "depth: Int, count: Int" .openClosure,
    method "iota" "arguments: List[Value], parameters: Int" .applyBranch,
    method "unfoldBlock"
      "head: NeutralHead, spine: List[Eliminator], decreasing: Int,\n      count: Int, self: Int => Value" .applyRecursive
  ] ++ "}\n"

end Tautic.Control.Scala
