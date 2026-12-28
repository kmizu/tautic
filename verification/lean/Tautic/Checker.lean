import Tautic.NbE

namespace Tautic.Dependent.Checker
open Tm NbE

deriving instance DecidableEq for Tm

def lookup : (Γ : Ctx) → (i : Nat) → Option { a // Has Γ i a }
  | [], _ => none
  | a :: _, 0 => some ⟨wk a, .here⟩
  | _ :: Γ, i+1 => do
    let ⟨a, h⟩ ← lookup Γ i
    return ⟨wk a, .there h⟩

abbrev Inferred (Γ : Ctx) (t : Tm) := { a // Typed Γ t a }
abbrev Engine := (Γ : Ctx) → (t : Tm) → Option (Inferred Γ t)

def kind (run : Engine) (Γ : Ctx) (t : Tm) : Option { i // Typed Γ t (sort i) } := do
  let ⟨a, h⟩ ← run Γ t
  match a with
  | sort i => return ⟨i, h⟩
  | _ => none

-- Recheck target formation when invoking declarative conversion.
def move (run : Engine) (n : Nat) {Γ t a} (h : Typed Γ t a) (b : Tm) :
    Option (PLift (Typed Γ t b)) := do
  if he : a = b then return ⟨he ▸ h⟩
  match a, b with
  | sort i, sort j =>
    if hl : leq i j then return ⟨.cumulative h hl⟩ else none
  | x, y =>
    let ⟨_, hy⟩ ← kind run Γ y
    let ⟨hc⟩ ← certify n x y
    return ⟨.conversion h hy hc⟩

def infer : Nat → Engine
  | 0, _, _ => none
  | _+1, _, sort i =>
    match he : succK i with
    | some j => some ⟨sort j, .universeK he⟩
    | none => none
  | _+1, Γ, var i => do
    let ⟨a, h⟩ ← lookup Γ i
    return ⟨a, .variableK h⟩
  | n+1, Γ, pi a b => do
    let ⟨i, hi⟩ ← kind (infer n) Γ a
    let ⟨j, hj⟩ ← kind (infer n) (a :: Γ) b
    return ⟨sort (piSort i j), .piK hi hj⟩
  | n+1, Γ, lam a t => do
    let ⟨_, ha⟩ ← kind (infer n) Γ a
    let ⟨b, hb⟩ ← infer n (a :: Γ) t
    return ⟨pi a b, .lamK ha hb⟩
  | n+1, Γ, app f x => do
    let ⟨ft, hf⟩ ← infer n Γ f
    let ⟨nf, _⟩ ← normalize n ft
    match nf with
    | pi a b =>
      let ⟨hp⟩ ← move (infer n) n hf (pi a b)
      let ⟨_, hx⟩ ← infer n Γ x
      let ⟨ha⟩ ← move (infer n) n hx a
      let ⟨r, _⟩ ← normalize n (inst b x)
      let ⟨hr⟩ ← move (infer n) n (.appK hp ha) r
      return ⟨r, hr⟩
    | _ => none

def inferred (n : Nat) (Γ : Ctx) (t : Tm) := (infer n Γ t).map Subtype.val

def check (n : Nat) (Γ : Ctx) (t b : Tm) : Bool :=
  (infer n Γ t).any fun v => (move (infer n) n v.property b).isSome

theorem infer_sound {n Γ t a} (h : inferred n Γ t = some a) : Typed Γ t a := by
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact v.property

theorem check_sound {n Γ t a} (h : check n Γ t a) : Typed Γ t a := by
  unfold check at h
  cases he : infer n Γ t with
  | none => simp [he] at h
  | some v => rw [he] at h; exact ((move (infer n) n v.property a).get h).down

-- Each successful observation of the Rust kernel is replayed by kernel
-- reduction. Exact readback equality is stronger than convertibility.
-- The Rust kernel can return a type that is already computed in part, so
-- the types are compared by their normal forms.
structure Observation where
  term : Tm
  inferredType : Tm
  expected : Tm
  readback : Tm
  other : Tm

def agrees (n : Nat) (o : Observation) : Bool :=
  check n [] o.term o.inferredType &&
  decide ((inferred n [] o.term).map (fun a => (normalize n a).map Subtype.val) =
    some ((normalize n o.inferredType).map Subtype.val)) &&
  check n [] o.term o.expected && check n [] o.other o.expected &&
  decide ((normalize n o.term).map Subtype.val = some o.readback) &&
  convertible n o.term o.other

def Valid (o : Observation) : Prop :=
  Typed [] o.term o.inferredType ∧ Typed [] o.term o.expected ∧
  Typed [] o.other o.expected ∧ (Conv o.term o.readback ∧ Normal o.readback) ∧ Conv o.term o.other

theorem correspondence {n o} (h : agrees n o) : Valid o := by
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi, _⟩, hc⟩, ho⟩, hn⟩, he⟩ := h
  exact ⟨check_sound hi, check_sound hc, check_sound ho, normalize_sound hn, convertible_sound he⟩

end Tautic.Dependent.Checker