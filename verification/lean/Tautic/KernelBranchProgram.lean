import Tautic.KernelBranchPlan

namespace Tautic.Dependent.Link.Inductive.Branches
open Kernel Kernel.Term Source
variable {r : Rules} {M : Interpretation r} {ds : List Description} {C L : Context}
  {t a m x : Term} {xs ps : Terms} {n k : Nat} {us : List Family}

variable {zs : Terms} {str : StrOp → List Input → Option Output}
  {defs : List Decl} {reg : Registry} {δ : String → Option Term}

def load (reg : Registry) (n : Nat) (ds : List Description) :
    Context → Terms → Option Context
  | C, [] => some C
  | C, t::ts => do
    if accepts reg C n t then
      let L ← Graded.choose reg n ds C t ds
      load reg n ds L ts
    else none

def Verified (r : Rules) (reg : Registry) (n : Nat) (z : Term) :=
  SN r z ∧ ∃ C, Certified r C.toHeader ∧ Obligations r reg C n z

theorem load_sound {M : Interpretation (reg.rules δ str)} (ok : Stable (reg.rules δ str))
    (lib : Stock M ds) (h : ValidCtx _ M C)
    (p : load reg n ds C zs = some L) :
    ValidCtx _ M L ∧ ∀ t ∈ zs, Verified (reg.rules δ str) reg n t := by
  induction zs generalizing C with
  | nil => cases p; exact ⟨h,by simp⟩
  | cons z zs ih =>
    rw [load] at p
    split at p
    · rename_i check
      obtain ⟨G,g,u⟩ := Option.bind_eq_some_iff.mp p
      obtain ⟨b,x⟩ := Graded.choose_sound ok lib h (fun _ i => i) g
      obtain ⟨w,y⟩ := ih b u
      exact ⟨w,List.forall_mem_cons.mpr ⟨⟨x,C,h.certified,obligations ok h check⟩,y⟩⟩
    · contradiction

def prepareAll (n : Nat) (us : List Family) (zs inputs : Terms) : Option Context := do
  let (C,ds) ← catalogue n 2 scalars [] us
  let G ← constants n C ((zs ++ inputs).flatMap (literals n)).eraseDups
  load (Graded.registry us) n ds G zs

theorem prepared (ok : Stable ((Graded.registry us).rules δ str))
    (p : prepareAll n us zs xs = some L) :
    let r := (Graded.registry us).rules δ str
    Certified r L.toHeader ∧ (∀ F ∈ us, Safe r F) ∧
      ∀ z ∈ zs, Verified r (Graded.registry us) n z := by
  obtain ⟨⟨G,ds⟩,a,b⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨J,v,k⟩ := Option.bind_eq_some_iff.mp b
  have base := import_scalar (import_scalar
    (init (fun _ => Candidate.top ((Graded.registry us).rules δ str))) (id := 0) (.inl rfl)) (id := 1) (.inr rfl)
  obtain ⟨⟨N,h,m⟩,s⟩ := catalogue_sound ok base (Nat.le_refl 2) ⟨rfl,rfl,by simp⟩ a
  obtain ⟨q,u⟩ := load_sound ok m (constants_sound ok h m v) k
  exact ⟨q.certified,s,u⟩

def program (n : Nat) (us : List Family) (zs : Terms) (defs : List Decl) (t x : Term) :=
  let inputs := t :: x :: defs.flatMap (fun d => [d.ty,d.value.body])
  (prepareAll n us zs inputs).any fun C =>
    Source.verify C.toHeader n defs t x || unfolded C.toHeader n defs t x

theorem total (p : program n us zs defs t x) :
    let reg := Graded.registry us
    let r := Source.rules reg str defs
    (∀ F ∈ us, Safe r F) ∧ (∀ z ∈ zs, Verified r reg n z) ∧ (∀ d ∈ defs, Total r d) ∧
      SN r t ∧ SN r x ∧ x ≠ bot := by
  simp only [program] at p
  cases e : prepareAll n us zs (t :: x :: defs.flatMap (fun d => [d.ty,d.value.body])) with
  | none => simp [e] at p
  | some L =>
    rw [e,Option.any_some] at p
    have lib : prepare defs := by
      rcases Bool.or_eq_true_iff.mp p with h | h
      · exact (Bool.and_eq_true_iff.mp h).1
      · simp only [unfolded,Bool.and_eq_true] at h; exact h.1.1
    have ok := (Graded.registry us).stable (eager (library defs))
      (fun x => (safe_library lib).closed_body x) str
    obtain ⟨h,a,b⟩ := prepared ok e
    refine ⟨a,b,?_⟩
    rcases Bool.or_eq_true_iff.mp p with v | v
    · exact Source.verified (fun _ => h) v
    · exact expanded (fun stable => (prepared stable e).1) v

theorem consistent (n us zs defs t) : program n us zs defs t bot = false := by
  cases h : program n us zs defs t bot with
  | false => rfl
  | true => exact False.elim ((total (str := fun _ _ => none) h).2.2.2.2.2 rfl)

end Tautic.Dependent.Link.Inductive.Branches
