import Tautic.KernelDynamicBuiltin

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

namespace Dynamic
open Kernel.Sized
variable {S : Schema} {H K : Header} {i : Nat}

variable {δ : String → Option Term} {xs : Kernel.Terms} {ds : List Decl} {reg : Kernel.Registry}
  {str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}

def assemble (S : Schema) (n : Nat) : Nat → Header → Kernel.Terms → Option Header
  | _, H, [] => some H
  | i, H, x::xs => (register S n i H x).bind fun K => assemble S n (i+1) K xs

theorem assembled (h : Frame (reg.rules δ str) S i H) (ok : Stable (reg.rules δ str))
    (ar : reg.params S.name = some 0) (p : assemble S n i H xs = some K) :
    Certified (reg.rules δ str) K ∧ ∀ x ∈ xs, SN (reg.rules δ str) x ∧ inScope 0 x := by
  induction xs generalizing i H with
  | nil => cases p; exact ⟨h.certified,by simp⟩
  | cons x xs ih =>
    obtain ⟨L,f,m⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨a,b⟩ := register_sound h ok ar f
    obtain ⟨c,d⟩ := ih a m
    exact ⟨c,List.forall_mem_cons.mpr ⟨b,d⟩⟩

-- No extra import list is required. Discovery only suggests terms. Each
-- discovered atom is checked independently before any dependent checking.
def atoms : Nat → Term → Kernel.Terms
  | 0, _ => []
  | _+1, .var _ => []
  | n+1, .node h es =>
    match h with
    | .ctor .. | .fix .. | .group .. | .intLit .. | .strLit .. | .cases .. => [.node h es]
    | .intOp .. | .strOp .. => .node h [] :: es.flatMap (fun e => atoms n e.2)
    | _ => es.flatMap (fun e => atoms n e.2)

def collect (n : Nat) (ds : List Decl) (t a : Term) :=
  ((t :: a :: ds.flatMap (fun d => [d.ty,d.value.body])).flatMap (atoms n)).eraseDups

def imports (S : Schema) (n : Nat) (xs : Kernel.Terms) :=
  if S.name == "False" then none else assemble S n 0 (start S) xs

def accept (S : Schema) (n : Nat) (ds : List Decl) (t a : Term) :=
  (imports S n (collect n ds t a)).any fun H =>
    Source.verify H n ds t a || unfolded H n ds t a

theorem certified (ok : Stable (reg.rules δ str)) (ar : reg.params S.name = some 0)
    (p : imports S n xs = some K) :
    Certified (reg.rules δ str) K ∧ ∀ x ∈ xs, SN (reg.rules δ str) x ∧ inScope 0 x := by
  unfold imports at p
  split at p
  · contradiction
  · rename_i ne
    exact assembled (initial _ (by simpa using ne)) ok ar p

theorem total (ar : reg.params S.name = some 0) (p : accept S n ds t a) :
    (∀ d ∈ ds, Total (rules reg str ds) d) ∧ SN (rules reg str ds) t ∧
    SN (rules reg str ds) a ∧ a ≠ bot ∧
    (∀ x ∈ collect n ds t a, SN (rules reg str ds) x ∧ inScope 0 x) := by
  unfold accept at p
  cases h : imports S n (collect n ds t a) with
  | none => simp [h] at p
  | some K =>
    rw [h,Option.any_some] at p
    have lib : prepare ds := by
      rcases Bool.or_eq_true_iff.mp p with q | q
      · exact (Bool.and_eq_true_iff.mp q).1
      · simp only [unfolded,Bool.and_eq_true] at q; exact q.1.1
    have cl : ∀ {f z}, Kernel.eager (library ds) f = some z → inScope 0 z :=
      fun q => (safe_library lib).closed_body q
    have atomsOk := (certified (reg.stable _ (@cl) str) ar h).2
    suffices (∀ d ∈ ds, Total (rules reg str ds) d) ∧ SN (rules reg str ds) t ∧
        SN (rules reg str ds) a ∧ a ≠ bot from
      ⟨this.1,this.2.1,this.2.2.1,this.2.2.2,atomsOk⟩
    rcases Bool.or_eq_true_iff.mp p with q | q
    · exact Source.verified (fun ok => (certified ok ar h).1) q
    · exact expanded (fun ok => (certified ok ar h).1) q

end Dynamic


end Tautic.Dependent.Link.Source
