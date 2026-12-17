import Tautic.SemanticFundamental

namespace Tautic.Dependent.Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

open Kernel (Term SN Stable subst)
open Kernel.Embed (raw)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK}

def absurdTy : Tm := .pi (.sort .prop) (.var 0)

theorem absurd_interp (r W) :
    Eval r W absurdTy (sort .prop)
      (piVal r (sort .prop) (var 0) (sortVal r .prop) (fun _ u => u)) := by
  have q : All r W (.sort .prop) (.var 0) .prop (fun _ u => u) := by
    intro y u _ V τ h
    exact h.real 0
  exact eval_pi (eval_sort _ _ _) q

theorem no_bottom {z : Term} (p : Good r (pi (sort .prop) (var 0)) (meaning W t) v)
    (h : (decode r (pi (sort .prop) (var 0))
      (piVal r (sort .prop) (var 0) (sortVal r .prop) (fun _ u => u)) (meaning W t) v).mem z) :
    (Candidate.bottom r).mem (Kernel.app z (Kernel.sort .prop)) := by
  have eq (x : Code) : plug (var 0) x = x := by
    induction x using Quotient.ind with
    | _ x => exact beta (.var 0) x
  have c (x : Code) (hx : Is x (sort .prop)) : Is (plug (var 0) x) (sort .prop) := by
    rw [eq]; exact hx
  rw [decode_pi p c (isSort .prop)] at h
  let P := generic (sort .prop)
  have fp : Formula P := .atom (.root _)
  have g : Good r (sort .prop) P (box (Candidate.bottom r)) := by
    refine ⟨⟨_,sortInterp _,fp⟩,?_⟩
    rw [space_prop]
    exact ⟨_,rfl⟩
  have d : (decode r (sort .prop) (sortVal r .prop) P (box (Candidate.bottom r))).mem
      (Kernel.sort .prop) := by
    rw [decode_sort]
    exact Kernel.passive_sn (cs := []) (h := .sort _) trivial (by simp)
  have l : (decode r (plug (var 0) P) (box (Candidate.bottom r))
      (app (meaning W t) P) (call r _ _ _ v P (box (Candidate.bottom r)))).mem
      (Kernel.app z (Kernel.sort .prop)) := h.2 ⟨_,_,g⟩ _ d
  rw [eq,decode,if_pos fp,read_box] at l
  exact l

theorem full_scope (h : Full Γ t a) : Kernel.inScope Γ.length (raw t) := by
  induction h with
  | sort => simp [raw,Kernel.sort,Kernel.inScope]
  | var m =>
    simp only [raw,Kernel.inScope]
    induction m with
    | here => simp
    | there _ ih => simpa
  | app _ _ _ _ _ _ ih jh => exact Kernel.scope_app.mpr ⟨ih,jh⟩
  | pi _ _ ih jh | lam _ _ _ ih _ jh =>
    simp only [List.length_cons] at jh
    simp [raw,Kernel.pi,Kernel.lam,Kernel.inScope,Kernel.plain,Kernel.bindOne,ih,jh]
  | lift _ _ h | conv _ _ _ h _ | eta _ _ _ _ h _ _ _ => exact h

theorem full_consistency (h : Full [] t absurdTy) : False := by
  let e : Kernel.Registry := ⟨fun _ => none,none⟩
  let δ : String → Option Term := fun _ => none
  let str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output := fun _ _ => none
  have cl : ∀ {f u}, δ f = some u → Kernel.inScope 0 u := by intros; contradiction
  let r := e.rules δ str
  have ok : Stable r := e.stable δ (@cl) str
  have z := computes ok h (ready_empty r)
    (identity_subst (ready_empty r) empty_valid)
  obtain ⟨v,_,k,_⟩ := id z
  have m := z.mem (ready_empty r) k ⟨_,absurd_interp _ _⟩
  rw [Kernel.subst_id] at m
  have s : Kernel.inScope 0 (raw t) := full_scope h
  exact Kernel.bottom_uninhabited e δ (@cl) str
    (Kernel.scope_app.mpr ⟨s,by simp [Kernel.sort,Kernel.inScope]⟩)
    (no_bottom (k.good (ready_empty r)) m)

theorem consistency (h : Typed [] t absurdTy) : False :=
  full_consistency (regular h empty_valid).1

theorem checker_normal (ok : Stable r) {n} (p : Checker.check n [] t a) :
    Kernel.inScope 0 (raw t) ∧ SN r (raw t) :=
  ⟨Kernel.Embed.scope (Checker.check_sound p),strong_normalization ok (Checker.check_sound p) .nil⟩

theorem checker_consistent (n t) : Checker.check n [] t absurdTy = false := by
  cases h : Checker.check n [] t absurdTy with
  | false => rfl
  | true => exact False.elim (consistency (Checker.check_sound h))

theorem type_normal (ok : Stable r) (p : Typed Γ t a) (h : Context Γ) : SN r (raw a) := by
  obtain ⟨_,l⟩ := h.ready r
  obtain ⟨_,k⟩ := (regular p h.valid).2
  have m := (computes ok k l (identity_subst l h.valid)).normal
  rw [Kernel.subst_id] at m
  exact m

theorem observation {o : Checker.Observation} (ok : Stable r) (p : Checker.Valid o) :
    SN r (raw o.term) ∧ SN r (raw o.other) ∧
    SN r (raw o.inferredType) ∧ SN r (raw o.expected) :=
  ⟨strong_normalization ok p.1 .nil,strong_normalization ok p.2.2.1 .nil,
    type_normal ok p.1 .nil,type_normal ok p.2.1 .nil⟩

-- The same conclusion holds for a target presented through arbitrary
-- untyped beta/eta conversion, with no formation assumption on the path.
theorem no_convertible_absurd (p : Typed [] t a) (h : Conv a absurdTy) : False :=
  consistency (.conversion p
    (.piK (i := .type 0) (j := .prop) (.universeK rfl) (.variableK .here)) h)

end
end Tautic.Dependent.Sem
