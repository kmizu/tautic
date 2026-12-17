import Tautic.KernelMotive
import Tautic.KernelNat

namespace Tautic.Kernel.NaturalRec
open Term Stage NatExample

variable {r : Rules} {m z s x : Term} {P : Term → Candidate r}

def stepArm (s : Term) := app (app s (var 0)) (app (var 2) (var 0))
def recBody (m z s : Term) := casesOn "N" [] m (var 0) (arms z (stepArm s))
def recType (m : Term) := pi nat (app m (var 0))
def recFn (m z s : Term) := fix 0 (recType m) (lam nat (recBody m z s))

def Coherent (P : Term → Candidate r) :=
  ∀ x y, Data r spec x → Steps r x y → P x = P y

def indexed (p : Coherent P) : Motive r spec Unit where
  fiber _ := Data.candidate r spec
  data _ _ h := h
  result _ := P
  stable _ := p

def StepAt (P : Term → Candidate r) (s : Term) :=
  ∀ u, Data r spec u → ∀ y, (P u).mem y → (P (succ u)).mem (app (app s u) y)

theorem arm_sub (cs : inScope 0 s) (σ : Sub) (u : Term) :
    inst (subst (lift 1 σ) (stepArm s)) u = app (app s u) (app (σ 1) u) := by
  rw [Model.inst_lift]
  simp only [stepArm,sub_app,sub_closed cs]
  rfl

theorem check (ok : Stable r) (n : r.parameters "N" = some 0) (p : Coherent P)
    (cm : inScope 0 m) (cz : inScope 0 z) (cs : inScope 0 s)
    (sm : SN r m) (hz : (P zero).mem z) (hs : StepAt P s) :
    (indexed p).Check (recBody m z s) := by
  intro U σ imp i x hx nx
  have step : ∀ u, Below U u →
      (P (succ u)).mem (inst (subst (lift 1 (Model.push σ x)) (stepArm s)) u) := by
    intro u hu
    rw [arm_sub cs]
    exact hs u hu.1 _ (imp () u hu.1 hu)
  have sa := sn_of_sub ok (replace [var 0])
    ((P _).sn (step (var 0) ((small U).variable_mem 0)))
  change (P x).mem (subst _ _)
  rw [recBody,sub_cases,sub_closed cm]
  simp only [arms,List.map_cons,List.map_nil,subBranch,sub_closed cz]
  apply Data.eliminate (P x) ok nx.1 (by simp) sm _ (cover z n _)
  · intro v fields b q _ a
    rw [p x v hx q]
    rcases hit a n with ⟨rfl,rfl,rfl⟩ | ⟨u,rfl,rfl,rfl⟩
    · rwa [sub_closed cz]
    · exact step u (nx.2 (pred_smaller q))
  · simp [arms,(P zero).sn hz,sa]

theorem recursion (ok : Stable r) (n : r.parameters "N" = some 0) (p : Coherent P)
    (cm : inScope 0 m) (cz : inScope 0 z) (cs : inScope 0 s)
    (sm : SN r (app m (var 0))) (hz : (P zero).mem z) (hs : StepAt P s)
    (hx : Data r spec x) : (P x).mem (app (recFn m z s) x) := by
  have a := sn_head (t := m) (xs := [var 0]) sm
  exact (indexed p).realize ok (a := nat) nat_sn (by simp [nat,ind,inScope])
    (pi_sn nat_sn sm) (check ok n p cm cz cs a hz hs) () x hx

end Tautic.Kernel.NaturalRec
