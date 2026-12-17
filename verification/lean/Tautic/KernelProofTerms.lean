import Tautic.KernelFarkas
import Tautic.KernelSimple

namespace Tautic.Kernel.Linear
open Term Arithmetic

variable {x y z t : Term} {xs ys : Terms} {v : Term → Int}

abbrev Context := Nat → Option Term
abbrev Infer := Term → Option Term

-- Interpret a de Bruijn hypothesis at its type in the current context.
def Fits (v : Term → Int) (Γ : Context) := ∀ i a, Γ i = some a → proves v a

def read (next : Infer) : List Int → Edges → Option (List Row × Edges)
  | [], es => some ([],es)
  | k::ks, (0,t)::es => do
    let a ← next t
    if (equation a).isSome then
      let (ws,rest) ← read next ks es
      some ((a,k)::ws,rest)
    else none
  | _, _ => none

def verify (next : Infer) (t : Term) (main aux : List Int) (es : Edges) : Option Term := do
  let (ws,rest) ← read next main es
  let (as_,left) ← read next aux rest
  if left.isEmpty && check t ws as_ then some t else none

-- A subchecker for arithmetic certificates under hypotheses. The full
-- kernel may use other forms of evidence and normalize targets first.
def infer (Γ : Context) : Nat → Infer
  | 0, _ => none
  | _+1, var i => Γ i
  | n+1, node (.farkas main aux) ((0,t)::es) => verify (infer Γ n) t main aux es
  | _, _ => none

def SoundAt (v : Term → Int) (next : Infer) :=
  ∀ t a, next t = some a → proves v a

theorem equation_target {c} (e : equation t = some c) : target t = some c := by
  unfold equation at e
  split at e
  · exact e
  · contradiction

theorem read_sound {next : Infer} {ks : List Int} {es rest : Edges} {ws : List Row}
    (ih : ∀ t, (0,t) ∈ es → ∀ a, next t = some a → proves v a)
    (p : read next ks es = some (ws,rest)) :
    (∀ w ∈ ws, valid v w) ∧ rest ⊆ es := by
  induction ks generalizing es ws with
  | nil => simp [read] at p; simp [p.1,p.2]
  | cons k ks ihs =>
    cases es with
    | nil => cases p
    | cons b es =>
      obtain ⟨k',x⟩ := b
      cases k' with
      | succ => cases p
      | zero =>
        rw [read] at p
        obtain ⟨a,e,u⟩ := Option.bind_eq_some_iff.mp p
        dsimp only at u
        split at u
        · rename_i h
          obtain ⟨c,eq⟩ := Option.isSome_iff_exists.mp h
          obtain ⟨⟨l,r⟩,f,g⟩ := Option.bind_eq_some_iff.mp u
          dsimp only at g
          cases g
          obtain ⟨d,hd,z⟩ := ih x (by simp) _ e
          rw [equation_target eq] at hd
          cases hd
          obtain ⟨m,l⟩ := ihs (fun t h => ih t (by simp [h])) f
          exact ⟨List.forall_mem_cons.mpr ⟨⟨_,eq,z⟩,m⟩,fun _ h => List.mem_cons_of_mem _ (l h)⟩
        · contradiction

theorem verify_sound {next : Infer} {ks ls : List Int} {es : Edges}
    (ih : ∀ t, (0,t) ∈ es → ∀ a, next t = some a → proves v a)
    (p : verify next t ks ls es = some y) : proves v y := by
  obtain ⟨⟨ws,rs⟩,e,h⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨⟨aux,zs⟩,f,g⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at g
  split at g
  · rename_i q
    cases g
    obtain ⟨l,sub⟩ := read_sound ih e
    exact sound (Bool.and_eq_true_iff.mp q).2 v
      (List.forall_mem_append.mpr ⟨l,(read_sound (fun x hx => ih x (sub hx)) f).1⟩)
  · contradiction

theorem inference {Γ : Context} (fit : Fits v Γ) (n) : SoundAt v (infer Γ n) := by
  induction n with
  | zero => intro t a h; simp [infer] at h
  | succ n ih =>
    intro t a h
    unfold infer at h
    split at h
    · contradiction
    · exact fit _ _ h
    · rename_i e
      cases Nat.succ.inj e
      exact verify_sound (fun x _ => ih x) h
    · contradiction

theorem consistent (n t) : infer (fun _ => none) n t ≠ some (ind "False") := by
  intro h
  obtain ⟨c,p,q⟩ := inference (v := fun _ => 0) (Γ := fun _ => none)
    (by intro _ _ e; contradiction) n _ _ h
  change some Claim.absurd = some c at p
  cases p
  exact q

end Tautic.Kernel.Linear
