import Tautic.KernelEvidence
import Tautic.KernelModel

namespace Tautic.Kernel.Linear.Test
open Term

variable {e : Registry} {δ : String → Option Term} {str : StrOp → List Input → Option Output}

def eqBool (x) := apps (ind "Eq") [ind "Bool",x,ctor "Bool" "True"]
def upper (x) := eqBool (intOp .le [x,intLit 0])
def lower (x) := eqBool (intOp .lt [intLit 0,x])
def absurd := ind "False"
def translated := eqBool (intOp .le [intOp .add [var 2,intLit 1],intLit 1])
def inner := farkas translated [(var 1,1)] []
def derive := farkas absurd [(inner,1),(var 0,1)] []
def missing := farkas absurd [(inner,1)] []
def theoremTerm := lam intTy (lam (upper (var 0)) (lam (lower (var 1)) derive))
def theoremType := pi intTy (pi (upper (var 0)) (pi (lower (var 1)) absurd))

def ctx : Context
  | 0 => some (lower (var 2))
  | 1 => some (upper (var 2))
  | _ => none

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem accepted : infer ctx 3 derive = some absurd := by rfl
theorem rejected : infer ctx 3 missing = none := by rfl

theorem abstract_proof {r : Rules} {σ : Sub} {A B : Candidate r} {a b : Term}
    (ok : Stable r) (ann : SN r (subst σ a))
    (k : ∀ x, A.mem x → B.mem (subst (Model.push σ x) b)) :
    (Model.arrow A B).mem (subst σ (lam a b)) := by
  have eq : subst σ (lam a b) = lam (subst σ a) (subst (lift 1 σ) b) := by
    simp [lam,sub_node,plain,bindOne,lift_zero]
  rw [eq]
  intro x hx
  apply B.beta ok ann (A.sn hx)
  rw [Model.inst_lift]
  exact k x hx

def interpretation (cl : Preserves (e.rules δ str)) (v : Term → Int) :=
  Model.arrow (Candidate.top _) (Model.arrow (evidence cl v (upper (var 2)))
    (Model.arrow (evidence cl v (lower (var 2))) (evidence cl v absurd)))

theorem extend {r σ t} (p : NormalSub r σ) (h : SN r t) : NormalSub r (Model.push σ t) := by
  intro i
  cases i with
  | zero => exact h
  | succ => exact p _

theorem interpreted (ok : Stable (e.rules δ str)) (cl : Preserves (e.rules δ str))
    (v : Term → Int) : (interpretation cl v).mem theoremTerm := by
  rw [← subst_id theoremTerm]
  apply abstract_proof ok (simple_sn ok var_sn (by rfl))
  intro x hx
  have s := extend var_sn ((Candidate.top _).sn hx)
  apply abstract_proof ok (simple_sn ok s (by rfl))
  intro p hp
  have t := extend s hp.1
  apply abstract_proof ok (simple_sn ok t (by rfl))
  intro q hq
  apply realizes ok cl (extend t hq.1) _ accepted (by rfl)
  intro i a h
  match i with
  | 0 => cases h; exact hq
  | 1 => cases h; exact hp
  | _+2 => contradiction

theorem normal (ok : Stable (e.rules δ str)) (cl : Preserves (e.rules δ str)) :
    SN (e.rules δ str) theoremTerm ∧ SN (e.rules δ str) theoremType := by
  refine ⟨(interpretation cl _).sn (interpreted ok cl (fun _ => 0)),?_⟩
  rw [← subst_id theoremType]
  exact simple_sn ok var_sn (by rfl)

end Tautic.Kernel.Linear.Test
