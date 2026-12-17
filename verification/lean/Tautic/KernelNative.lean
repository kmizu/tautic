import Tautic.KernelPackage
import Tautic.KernelPositive

namespace Tautic.Kernel.Native
open Term Positive

variable {r : Rules} {A B : Candidate r} {as : List (Candidate r)} {f t : Term} {xs : Terms}

def arrows (as : List (Candidate r)) (b : Candidate r) :=
  as.foldr Model.arrow b

inductive Args (r : Rules) : List (Candidate r) → Terms → Prop where
  | nil : Args r [] []
  | cons {a as x xs} : Candidate.mem a x → Args r as xs → Args r (a::as) (x::xs)

theorem Args.sn (h : Args r as xs) : ∀ x ∈ xs, SN r x := by
  induction h with
  | nil => simp
  | cons p _ i => exact List.forall_mem_cons.mpr ⟨Candidate.sn _ p,i⟩

theorem Args.length (h : Args r as xs) : xs.length = as.length := by
  induction h <;> simp_all

theorem Args.select (h : Args r as xs) {i : Nat} {x : Term} (p : xs[i]? = some x) :
    ∃ a : Candidate r, as[i]? = some a ∧ a.mem x := by
  induction h generalizing i with
  | nil => simp at p
  | cons hx _ ih =>
    cases i with
    | zero => simp at p; subst x; exact ⟨_,rfl,hx⟩
    | succ => exact ih p

theorem curry (h : ∀ xs, Args r as xs → B.mem (apps f xs)) : (arrows as B).mem f := by
  induction as generalizing f with
  | nil => exact h [] .nil
  | cons a as i =>
    intro x px
    exact i (f := app f x) (fun xs k => h _ (.cons px k))

theorem invoke (h : (arrows as B).mem f) (k : Args r as xs) : B.mem (apps f xs) := by
  induction k generalizing f with
  | nil => exact h
  | cons p _ i => exact i (h _ p)

-- A constructor may be partially applied. The proof covers all applications
-- to any well-interpreted fields. Layout.Good also covers functional fields.
theorem constructor_mem (L : Layout r) (n) (ps : Terms) (hl : ps.length = L.params)
    (args : ∀ t ∈ ps, SN r t)
    (layout : ∀ fs, Args r as fs → L.Good n ps fs) :
    (arrows as (Data.candidate r L.family.data)).mem (apps (ctor L.name n) ps) := by
  apply curry
  intro fs h
  have p := L.construct hl args (layout fs h)
  rw [apps,List.foldl_append] at p
  exact p

-- The branch condition quantifies only over the fields of that constructor.
-- The motive, unused branches and supplied parameters are all reducible.
theorem case_mem (L : Layout r) (ok : Stable r) (ar : r.parameters L.name = some L.params)
    {ps : Terms} {m : Term} {bs : List Branch}
    (params : ∀ x ∈ ps, SN r x) (motive : SN r m)
    (branches : ∀ b ∈ bs, SN r b.2.2)
    (cover : ∀ n ps fs, L.accepts n ps fs →
      ∃ t, bs.find? (fun b : Branch => b.1 == n) = some (n,fs.length,t))
    (body : ∀ n ps fs b, ps.length = L.params → L.Good n ps fs →
      bs.find? (fun c : Branch => c.1 == n) = some (n,fs.length,b) →
      B.mem (subst (replace fs) b))
    (h : Data r L.family.data t) : B.mem (Kernel.casesOn L.name ps m t bs) :=
  L.eliminate B ok ar h params motive branches cover (fun n ps fs b _ => body n ps fs b)

end Tautic.Kernel.Native
