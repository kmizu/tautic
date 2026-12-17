import Tautic.KernelMachineQuote

namespace Tautic.Kernel.Machine
open Term
variable {r : Rules} {t u v x y z f a b : Term} {h : Head} {es ds : Edges}
  {σ : Sub} {k : Nat}

def nf (p : SN r t) : Term := (normalize (Job.raw p)).val

theorem correct (p : SN r t) : Steps r t (nf p) ∧ Join.Normal r (nf p) := by
  unfold nf
  exact ⟨by simpa only [Job.raw_term] using (normalize (Job.raw p)).property.1,
    (normalize (Job.raw p)).property.2⟩

theorem realizes (c : Join.Coherent r) (j : Job r) :
    (normalize j).val = Reduce.normalize r j.term j.normal :=
  (Join.strategy c j.normal (normalize j).property.1 (normalize j).property.2).symm

theorem agrees (c : Join.Coherent r) (p : SN r t) :
    nf p = Reduce.normalize r t p :=
  (Join.strategy c p (correct p).1 (correct p).2).symm

theorem canonical (c : Join.Coherent r) (p : SN r t) (s : Steps r t u) (h : Join.Normal r u) :
    nf p = u := (agrees c p).trans (Join.strategy c p s h)

def equal (p : SN r t) (q : SN r u) : Bool := nf p == nf q

theorem decides (c : Join.Coherent r) (p : SN r t) (q : SN r u) :
    equal p q ↔ Join.Convertible r t u := by
  rw [equal,agrees c,agrees c]
  exact Join.correct c p q

theorem idempotent (c : Join.Coherent r) (p : SN r t) :
    nf (sn_steps p (correct p).1) = nf p :=
  canonical c _ .refl (correct p).2

theorem threshold (c : Join.Coherent r) (p : SN r t) (q : SN r u) :
    ∃ k, ∀ n ≥ k, Join.compare r n t u = some (equal p q) := by
  rw [equal,agrees c,agrees c]
  exact Join.eventually p q

theorem invariant (c : Join.Coherent r) (p : SN r t) (s : Steps r t u) :
    nf p = nf (sn_steps p s) := by
  rw [agrees c,agrees c,Join.reduce_eq c p s]

end Tautic.Kernel.Machine
