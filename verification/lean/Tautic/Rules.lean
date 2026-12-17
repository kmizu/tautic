import Std

namespace Tautic

inductive SortK where
  | prop
  | type (level : Nat)
  deriving DecidableEq, Repr

open SortK

def limit : Nat := 2147483647

def succK : SortK → Option SortK
  | prop => some (type 0)
  | type i => if i < limit then some (type (i+1)) else none

def leq : SortK → SortK → Bool
  | prop, prop => true
  | type i, type j => i ≤ j
  | _, _ => false

def piSort : SortK → SortK → SortK
  | _, prop => prop
  | prop, type j => type j
  | type i, type j => type (max i j)

theorem universe_strict {a b} (h : succK a = some b) :
    leq b a = false ∧ ∃ i, b = type i ∧ i ≤ limit := by
  cases a with
  | prop => simp [succK] at h; subst b; simp [leq, limit]
  | type i =>
    simp [succK] at h
    obtain ⟨hi, rfl⟩ := h
    simp [leq]; omega

theorem cumulative_trans {a b c} (h : leq a b) (k : leq b c) : leq a c := by
  cases a <;> cases b <;> cases c <;> simp_all [leq] <;> omega

theorem pi_prop (a b) : piSort a b = prop ↔ b = prop := by
  cases a <;> cases b <;> simp [piSort]

theorem pi_predicative {a b n} (h : piSort (type a) (type b) = type n) :
    a ≤ n ∧ b ≤ n := by simp [piSort] at h; omega

def fieldOK : SortK → SortK → Bool
  | type i, type j => j ≤ i
  | _, _ => true

theorem no_large_field {i j} (h : fieldOK (type i) (type j)) : j ≤ i := by
  simpa [fieldOK] using h

-- Field metadata is recomputed from checked types and direct de Bruijn indices.
structure Field where
  proof : Bool
  forced : Bool

def singletonOK : List (List Field) → Bool
  | [] => true
  | [fs] => fs.all fun f => f.proof || f.forced
  | _ => false

def elimOK (source target : SortK) (cs : List (List Field)) : Bool :=
  source != prop || target == prop || singletonOK cs

theorem safe_elim {n cs} (h : elimOK prop (type n) cs) :
    cs = [] ∨ ∃ fs, cs = [fs] ∧ ∀ f ∈ fs, f.proof = true ∨ f.forced = true := by
  cases cs with
  | nil => exact Or.inl rfl
  | cons fs rest =>
    cases rest <;> simp_all [elimOK, singletonOK, List.all_eq_true]

abbrev Signature := Nat × Nat -- name id and arity

def coverage (ctors branches : List Signature) : Bool :=
  ctors.length == branches.length && (branches.zip ctors).all (fun p => p.1 == p.2)

theorem coverage_exact (cs bs) : coverage cs bs = true ↔ cs = bs := by
  induction cs generalizing bs with
  | nil => cases bs <;> simp [coverage]
  | cons c cs ih =>
    cases bs with
    | nil => simp [coverage]
    | cons b bs =>
      simp [coverage] at ih ⊢
      grind

-- Normalize binder names away. Inductive declarations may choose any telescope.
inductive Shape where
  | type0 | var (i : Nat) | other
  deriving DecidableEq, BEq, Repr

structure Constructor where
  name : String
  fields : Nat
  indices : List Shape
  deriving DecidableEq, BEq, Repr

structure InductiveK where
  sort : SortK
  params : List Shape
  indices : List Shape
  ctors : List Constructor
  deriving DecidableEq, Repr

def trueC : Constructor := ⟨"True", 0, []⟩
def falseC : Constructor := ⟨"False", 0, []⟩
def reflC : Constructor := ⟨"Refl", 0, [.var 0]⟩

def boolOK (d : InductiveK) : Bool :=
  decide (d.sort = type 0 ∧ d.params = [] ∧ d.indices = [] ∧
    (d.ctors = [trueC, falseC] ∨ d.ctors = [falseC, trueC]))

def eqOK (d : InductiveK) : Bool :=
  decide (d.sort = prop ∧ d.params = [.type0, .var 0] ∧ d.indices = [.var 1] ∧
    d.ctors = [reflC])

theorem comparison_has_constructor {d} (ok : boolOK d) (b : Bool) :
    (if b then trueC else falseC) ∈ d.ctors := by
  simp [boolOK] at ok
  rcases ok.2.2.2 with h | h <;> cases b <;> simp [h]

theorem equality_has_only_refl {d c} (ok : eqOK d) (hc : c ∈ d.ctors) :
    c = reflC ∧ d.indices = [.var 1] ∧ c.indices = [.var 0] := by
  simp [eqOK] at ok
  simp [ok.2.2.2] at hc
  subst c
  exact ⟨rfl, ok.2.2.1, rfl⟩

-- Witnesses against the old name-only admission rule, independent of testing.
theorem empty_counterexample :
    ∃ d : InductiveK, d.sort = type 0 ∧ d.ctors = [] ∧ boolOK d = false :=
  ⟨⟨type 0, [], [], []⟩, rfl, rfl, by decide⟩

end Tautic
