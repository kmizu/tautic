import Tautic.KernelFamilyLoad

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}

open Kernel (Data DataSpec Model.arrow)
open Kernel.Positive Kernel.Native
variable {M : Interpretation r} {s c : Signature} {ps xs : Kernel.Terms}

variable {D : Description} {name : String} {args prefix_ : List Signature}

open Source
variable {C L : Context} {F : Kernel.Family} {q : Kernel.CtorEntry}

variable {fs : List Kernel.Family} {ds : List Decl}
  {reg : Kernel.Registry} {strings : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}
  {z ty : Term}

def check (n : Nat) (fs : List Kernel.Family) (ds : List Decl) (z ty : Term) :=
  (families n 2 scalars fs).any fun C =>
    Source.verify C.toHeader n ds z ty || unfolded C.toHeader n ds z ty

-- No per-family proof obligations remain at this boundary.
theorem sound (p : check n fs ds z ty) :
    let r := rules reg strings ds
    (∀ F ∈ fs, Safe r F) ∧ (∀ d ∈ ds, Total r d) ∧ SN r z ∧ SN r ty ∧ ty ≠ bot := by
  unfold check at p
  cases e : families n 2 scalars fs with
  | none => simp [e] at p
  | some L =>
    rw [e,Option.any_some] at p
    have lib : prepare ds := by
      rcases Bool.or_eq_true_iff.mp p with h | h
      · exact (Bool.and_eq_true_iff.mp h).1
      · simp only [unfolded,Bool.and_eq_true] at h; exact h.1.1
    have ok := reg.stable (Kernel.eager (library ds))
      (fun x => (safe_library lib).closed_body x) strings
    refine ⟨(validated ok e).2,?_⟩
    rcases Bool.or_eq_true_iff.mp p with h | h
    · exact Source.verified (fun stable => (validated stable e).1) h
    · exact expanded (fun stable => (validated stable e).1) h

theorem consistent (n fs ds t) : check n fs ds t bot = false := by
  cases h : check n fs ds t bot with
  | false => rfl
  | true =>
    exact False.elim ((sound (reg := ⟨fun _ => none,none⟩)
      (strings := fun _ _ => none) h).2.2.2.2 rfl)

theorem telescope_normal {xs : Kernel.Terms} (h : SN r (xs.foldr Kernel.pi z)) :
    (∀ x ∈ xs, SN r x) ∧ SN r z := by
  induction xs with
  | nil => exact ⟨by simp,h⟩
  | cons x xs ih =>
    have a := Kernel.sn_child (h := .pi) (l := []) (rs := [Kernel.bindOne (xs.foldr Kernel.pi z)])
      (k := 0) h
    obtain ⟨l,m⟩ := ih (Kernel.sn_child (h := .pi) (l := [Kernel.plain x]) (k := 1) (rs := []) h)
    exact ⟨List.forall_mem_cons.mpr ⟨a,l⟩,m⟩

theorem args_normal {xs : Kernel.Terms} (h : SN r (Kernel.apps z xs)) :
    ∀ x ∈ xs, SN r x := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    have f := Kernel.Stage.sn_head (t := Kernel.app z x) (xs := xs) h
    have u := Kernel.sn_child (h := .app) (l := [Kernel.plain z]) (k := 0) (rs := []) f
    exact List.forall_mem_cons.mpr ⟨u,ih (z := Kernel.app z x) h⟩

theorem Safe.fields (h : Safe r F) (m : q ∈ F.constructors) :
    (∀ t ∈ F.params ++ F.indices, SN r t) ∧
    (∀ t ∈ q.fields ++ q.indices, SN r t) := by
  obtain ⟨ps,is⟩ := telescope_normal h.1
  obtain ⟨as_,b⟩ := telescope_normal (telescope_normal (h.2 _ m).2).2
  exact ⟨List.forall_mem_append.mpr ⟨ps,(telescope_normal is).1⟩,
    List.forall_mem_append.mpr ⟨as_,(List.forall_mem_append.mp (args_normal b)).2⟩⟩

end Tautic.Dependent.Link.Inductive
