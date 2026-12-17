import Tautic.KernelIndexed
import Tautic.KernelNaturalRec

namespace Tautic.Kernel.Vectors
open Term Stage NatExample Indexed

variable {r : Rules} {x y u t a m z s : Term} {i j : Nat} {A : Candidate r}

def numbers : Indexed.Family spec Nat where
  accepts i v := match i with
    | 0 => v = zero
    | _+1 => ∃ y, v = succ y
  projects i v j y := i = j+1 ∧ v = succ y
  child h := h.2

abbrev Number (r : Rules) := At r numbers

theorem number_zero : Number r 0 zero := by
  apply Indexed.construct (xs := []) (f := "N") (n := "Z") zero_mem
  intro ys p
  cases ys with
  | nil =>
    refine ⟨rfl,?_⟩
    intro j y h
    cases h.1
  | cons => cases p

theorem number_succ (h : Number r i x) : Number r (i+1) (succ x) := by
  apply Indexed.construct (xs := [x]) (f := "N") (n := "S") (succ_mem h.data)
  intro ys p
  cases ys with
  | nil => cases p
  | cons y ys =>
    cases p with
    | cons q e =>
      cases ys with
      | cons => cases e
      | nil =>
        refine ⟨⟨y,rfl⟩,?_⟩
        intro j z hz
        change i+1 = j+1 ∧ succ y = succ z at hz
        simp [succ,app,plain] at hz
        obtain ⟨rfl,rfl⟩ := hz
        exact h.steps q

theorem number_numeral (i) : Number r i (numeral i) := by
  induction i with
  | zero => exact number_zero
  | succ _ ih => exact number_succ ih


theorem head_closed {d : DataSpec} (h : Data r d x)
    (cl : inScope 0 x) (nf : Irred r x) : Constructor x := by
  apply (h.canonical .refl nf).resolve_left
  intro free
  clear h nf
  induction free with
  | base => simp [inScope] at cl
  | more _ _ k => exact k (scope_app.mp cl).1
  | guard _ _ mem _ k => exact k (scope_args cl _ mem)
  | blocked _ _ _ _ _ k => exact k (scope_cases.mp cl).2.2.1

theorem number_canonical (h : Number r i x) (cl : inScope 0 x) (nf : Irred r x) :
    x = numeral i := by
  have c := head_closed h.data cl nf
  have a := h.index .refl c
  induction i generalizing x with
  | zero => exact a
  | succ i ih =>
    obtain ⟨y,rfl⟩ : ∃ y, x = succ y := a
    have hy : Number r i y := h.project .refl c ⟨rfl,rfl⟩
    have fy : Irred r y := fun s => nf (s.right _)
    have cy := (scope_app.mp cl).2
    have q := head_closed hy.data cy fy
    exact congrArg succ (ih hy cy fy q (hy.index .refl q))

def Preserves (r : Rules) := ∀ {x y}, Step r x y → inScope 0 x → inScope 0 y

theorem normal_reduct (cl : Preserves r) (h : SN r t) (c : inScope 0 t) :
    ∃ u, Steps r t u ∧ inScope 0 u ∧ Irred r u := by
  induction h with
  | intro t _ ih =>
    by_cases red : ∃ u, Step r t u
    · obtain ⟨u,s⟩ := red
      obtain ⟨y,a,b,f⟩ := ih u s (cl s c)
      exact ⟨y,(Steps.tail .refl s).trans a,b,f⟩
    · exact ⟨_,.refl,c,fun s => red ⟨_,s⟩⟩

theorem number_unique (cl : Preserves r) (c : inScope 0 t)
    (h : Number r i t) (k : Number r j t) : i = j := by
  obtain ⟨u,q,a,f⟩ := normal_reduct cl h.data.sn c
  have e := (number_canonical (h.steps q) a f).symm.trans (number_canonical (k.steps q) a f)
  clear h k
  induction i generalizing j with
  | zero => cases j <;> cases e; rfl
  | succ i ih =>
    cases j with
    | zero => cases e
    | succ j =>
      simp [numeral,succ,app,plain] at e
      exact congrArg Nat.succ (ih e)

open NaturalRec in
theorem dependent (ok : Stable r) (n : r.parameters "N" = some 0) (P : Nat → Candidate r)
    (cm : inScope 0 m) (cz : inScope 0 z) (cs : inScope 0 s)
    (sm : SN r (app m (var 0))) (hz : (P 0).mem z)
    (hs : ∀ j y, Number r j y → ∀ v, (P j).mem v → (P (j+1)).mem (app (app s y) v))
    (h : Number r i x) : (P i).mem (app (recFn m z s) x) := by
  let M := Indexed.motive numbers (fun k _ => P k) (by intros; rfl)
  have body : M.Check (recBody m z s) := by
    intro U σ imp j t ht nx
    have step : ∀ k u, Number r k u → Below U u →
        (P (k+1)).mem (inst (subst (lift 1 (Model.push σ t)) (stepArm s)) u) := by
      intro k u hu q
      rw [arm_sub cs]
      exact hs k u hu _ (imp k u hu q)
    have sa := sn_of_sub ok (replace [var 0])
      ((P 1).sn (step 0 (var 0) ((fiber r numbers 0).variable_mem 0) ((small U).variable_mem 0)))
    change (P j).mem (subst _ _)
    rw [recBody,sub_cases,sub_closed cm]
    simp only [arms,List.map_cons,List.map_nil,subBranch,sub_closed cz]
    apply Indexed.eliminate (P j) ok (F := numbers) (i := j) ht nx (by simp)
      (sn_head (t := m) (xs := [var 0]) sm) _ (fun c a => cover z n _ c a.1)
    · intro v fields b _ _ a k pr
      rcases hit k n with ⟨rfl,rfl,rfl⟩ | ⟨w,rfl,rfl,rfl⟩
      · cases j with
        | zero => rwa [sub_closed cz]
        | succ =>
          obtain ⟨_,e⟩ := a
          cases e
      · cases j with
        | zero => cases a
        | succ j =>
          have q := pr j w ⟨rfl,rfl⟩
          exact step j w q.1 q.2
    · simp [arms,(P 0).sn hz,sa]
  exact M.realize ok (a := nat) nat_sn (by simp [nat,ind,inScope])
    (pi_sn nat_sn sm) body i x h

end Tautic.Kernel.Vectors
