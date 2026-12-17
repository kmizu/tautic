import Tautic.KernelClaims
import Tautic.KernelInduction

namespace Tautic.Kernel.Linear
open Term Arithmetic

variable {x y z t : Term} {xs ys : Terms} {v : Term → Int}

abbrev Row := Term × Int
def support (w : Row) : Terms := ((equation w.1).map atoms).getD []
def valid (v : Term → Int) (w : Row) := ∃ c, equation w.1 = some c ∧ truth v c

def witness {n : Nat} (k : Int) : Target n → Option (Witness n)
  | .le a => some ⟨a,false,k⟩
  | .eq a b => some ⟨sub a b,true,k⟩
  | _ => none

theorem witness_valid {n : Nat} {ρ} {k : Int} {a : Target n} {w : Witness n}
    (p : witness k a = some w) (h : trueAt ρ a) : holds ρ w := by
  cases a <;> simp [witness] at p
  all_goals subst w; simp [holds,trueAt] at *; omega

def row (xs : Terms) (w : Row) (h : support w ⊆ xs) : Option (Witness xs.length) :=
  match e : equation w.1 with
  | none => none
  | some c => witness w.2 (goal xs c (by simpa [support,e] using h))

theorem row_valid {w : Row} {h} {a : Witness xs.length}
    (p : row xs w h = some a) (q : valid v w) : holds (valuation v xs) a := by
  obtain ⟨c,e,g⟩ := q
  unfold row at p
  split at p
  · contradiction
  · rename_i k eq
    rw [e] at eq
    cases eq
    exact witness_valid p ((goal_exact _ _).mpr g)

def rows (xs : Terms) : (ws : List Row) → ws.flatMap support ⊆ xs →
    Option (List (Witness xs.length))
  | [], _ => some []
  | w::ws, h => do
    let a ← row xs w (fun _ p => h (List.mem_append_left _ p))
    let b ← rows xs ws (fun _ p => h (List.mem_append_right _ p))
    return a::b

theorem rows_valid {ws : List Row} {h} {as : List (Witness xs.length)}
    (p : rows xs ws h = some as) (q : ∀ w ∈ ws, valid v w) :
    ∀ a ∈ as, holds (valuation v xs) a := by
  induction ws generalizing as with
  | nil => simp [rows] at p; subst as; simp
  | cons w ws ih =>
    rw [rows] at p
    obtain ⟨a,e,g⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨b,m,z⟩ := Option.bind_eq_some_iff.mp g
    cases z
    rw [List.forall_mem_cons] at q ⊢
    exact ⟨row_valid e q.1,ih m q.2⟩

def accept (c : Claim) (ws aux : List Row) : Bool :=
  let xs := atoms c ++ ws.flatMap support ++ aux.flatMap support
  match rows xs ws (fun _ p => List.mem_append_left _ (List.mem_append_right _ p)),
      rows xs aux (fun _ p => List.mem_append_right _ p) with
  | some l, some r =>
    Arithmetic.verify l r (goal xs c (fun _ p => List.mem_append_left _ (List.mem_append_left _ p)))
  | _, _ => false

-- Inputs are the normalized proposition and the normalized types of
-- independently checked witnesses, paired with their original weights.
def check (t : Term) (ws aux : List Row) : Bool :=
  match target t with
  | some c => accept c ws aux
  | none => false

def proves (v : Term → Int) (t : Term) := ∃ c, target t = some c ∧ truth v c

theorem sound {ws aux : List Row} (p : check t ws aux) (v : Term → Int)
    (q : ∀ w ∈ ws ++ aux, valid v w) : proves v t := by
  unfold check at p
  split at p
  · rename_i c e
    refine ⟨c,e,?_⟩
    unfold accept at p
    dsimp only at p
    split at p
    · rename_i _ _ l g
      rw [List.forall_mem_append] at q
      apply (goal_exact _ _).mp
      apply Arithmetic.certificate_sound p
      exact List.forall_mem_append.mpr ⟨rows_valid l q.1,rows_valid g q.2⟩
    · contradiction
  · contradiction

end Tautic.Kernel.Linear
