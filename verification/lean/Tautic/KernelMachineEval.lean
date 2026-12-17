import Tautic.KernelMachineValue
import Tautic.KernelTranslate

namespace Tautic.Kernel.Machine
open Term
variable {r : Rules} {t u v x y z f a b : Term} {h : Head} {es ds : Edges}
  {σ : Sub} {k : Nat}

def argument (σ : Sub) (t : Term) {parent : Term} (p : SN r parent) (go : Engine r parent)
    (e : parent = node h es) (a : plain (subst σ t) ∈ es) : Answer r (subst σ t) :=
  go ⟨σ,t,child_sn (e ▸ p) a⟩ (by subst parent; exact .single (.child a))

def evaluateOne (σ : Sub) : (t : Term) → SN r (subst σ t) →
    Engine r (subst σ t) → Answer r (subst σ t)
  | var i, _, _ => ⟨.residual (σ i),.refl⟩
  | node .lam [(0,a),(1,b)], p, go =>
    let d := argument σ a p go (sub_lam σ a b) (by simp [plain,bindOne])
    ⟨.lambda d.value.term σ b,by
      change Steps r (subst σ (lam a b)) (lam _ _)
      rw [sub_lam]
      exact stepsUnder d.steps .lam [] 0 [_]⟩
  | node .pi [(0,a),(1,b)], p, go =>
    let d := argument σ a p go (sub_pi σ a b) (by simp [plain,bindOne])
    ⟨.product d.value.term σ b,by
      change Steps r (subst σ (pi a b)) (pi _ _)
      rw [sub_pi]
      exact stepsUnder d.steps .pi [] 0 [_]⟩
  | node .app [(0,f),(0,x)], p, go =>
    let g := argument σ f p go (sub_app σ f x) (by simp [plain])
    let y := argument σ x p go (sub_app σ f x) (by simp [plain])
    applyValue go p g.value y.value.term (by
      change Steps r (subst σ (app f x)) _
      rw [sub_app]
      exact (stepsLeft g.steps _).trans (stepsRight _ y.steps))
  | node .letE [(0,a),(0,x),(1,b)], p, go =>
    let y := argument σ x p go (sub_let σ a x b) (by simp [plain,bindOne])
    resume go p (t := letE (subst σ a) y.value.term (subst (lift 1 σ) b)) (by
      change Steps r (subst σ (letE a x b)) _
      rw [sub_let]
      exact stepsUnder y.steps .letE [_] 0 [_]) (Model.push σ y.value.term) b (by
        rw [← Model.inst_lift]
        exact .root (.zeta _ _ _))
  | node h es, p, go => fallback σ h es p go

def evaluate (j : Job r) : Answer r j.term :=
  evaluateOne j.env j.code j.normal (fun q _ => evaluate q)
termination_by j
decreasing_by assumption

end Tautic.Kernel.Machine
