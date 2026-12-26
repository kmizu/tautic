import Tautic.KernelClaims
import Tautic.KernelInduction

namespace Tautic.Kernel.Linear
open Term Arithmetic

variable {x y z t : Term} {xs ys : List Terms} {v : Term → Int}

abbrev Row := Term × Int
def read? (w : Row) : Option (Form × Bool) := (fact w.1).bind known
def support (w : Row) : List Terms := ((read? w).map (keys ·.1)).getD []
def valid (v : Term → Int) (w : Row) := ∃ c, fact w.1 = some c ∧ truth v c

def row (xs : List Terms) (w : Row) (h : support w ⊆ xs) : Option (Witness xs.length) :=
  match e : read? w with
  | none => none
  | some (f,eq) => some ⟨compile xs f (by simpa [support,e] using h),eq,w.2⟩

theorem row_valid {w : Row} {h} {a : Witness xs.length}
    (p : row xs w h = some a) (q : valid v w) : holds (valuation v xs) a := by
  obtain ⟨c,e,g⟩ := q
  unfold row at p
  split at p
  · contradiction
  · rename_i f eq h
    cases p
    have k : known c = some (f,eq) := by simpa [read?,e] using h
    simpa [holds,compile_exact] using known_exact k g

def rows (xs : List Terms) : (ws : List Row) → ws.flatMap support ⊆ xs →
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

def proves (v : Term → Int) (t : Term) := ∃ c, statement t = some c ∧ truth v c

theorem sound {ws aux : List Row} (p : check t ws aux) (v : Term → Int)
    (q : ∀ w ∈ ws ++ aux, valid v w) : proves v t := by
  unfold check at p
  split at p
  · rename_i c e
    refine ⟨c,target_statement e,?_⟩
    unfold accept at p
    dsimp only at p
    split at p
    · rename_i _ _ l g
      rw [List.forall_mem_append] at q
      apply goal_exact _ _
      apply Arithmetic.certificate_sound p
      exact List.forall_mem_append.mpr ⟨rows_valid l q.1,rows_valid g q.2⟩
    · contradiction
  · contradiction

end Tautic.Kernel.Linear
