import Tautic.Guards
namespace Tautic.Audit

structure Entry where
  index : Nat
  isPartial : Bool
  transparent : Bool
  property : Bool
  isAxiom : Bool
  isFamily : Bool
  deps : List Nat
  axioms : List Nat
  deriving Repr

abbrev Graph := Array Entry

def step (g : Graph) (a b : Entry) : Prop :=
  a ∈ g.toList ∧ b.index ∈ a.deps ∧ g[b.index]? = some b

def reports (a b : Entry) := b.index ∈ a.axioms

def allows (a b : Entry) : Bool :=
  (a.isPartial || !b.isPartial) &&
  (!b.isAxiom || a.axioms.contains b.index) &&
  b.axioms.all a.axioms.contains

def entryOK (g : Graph) (a : Entry) : Bool :=
  (!a.isPartial || (!a.transparent && !a.property && !a.isAxiom)) &&
  a.deps.all (fun i => match g[i]? with
    | some b => b.index == i && allows a b
    | none => false) &&
  a.axioms.all (fun i => match g[i]? with
    | some b => b.index == i && b.isAxiom
    | none => false)

def checkGraph (g : Graph) : Bool := g.toList.all (entryOK g)
variable {g : Graph} {a b : Entry}

theorem partial_opaque (h : checkGraph g) (mem : a ∈ g.toList) (p : a.isPartial) :
    a.transparent = false ∧ a.property = false ∧ a.isAxiom = false := by
  have ok := List.all_eq_true.mp h a mem
  simp [entryOK, p] at ok
  exact ⟨ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2⟩

theorem edge_valid (h : checkGraph g) (e : step g a b) :
    (a.isPartial = false → b.isPartial = false) ∧
    (b.isAxiom → reports a b) ∧ ∀ c, reports b c → reports a c := by
  have ok := List.all_eq_true.mp h a e.1
  simp only [entryOK, Bool.and_eq_true, List.all_eq_true] at ok
  have dep := ok.1.2 b.index e.2.1
  simp [e.2.2, allows, List.all_eq_true] at dep
  unfold reports
  grind

theorem graph_isolated (h : checkGraph g) (reach : Reach (step g) a b)
    (total : a.isPartial = false) : b.isPartial = false := by
  have guard : ∀ x y, step g x y → ¬ (x.isPartial = true) → ¬ (y.isPartial = true) := by
    intro x y he
    simpa using (edge_valid h he).1
  simpa using total_isolated (step g) (fun x => x.isPartial) guard reach (by simp [total])

theorem graph_audited (h : checkGraph g) (reach : Reach (step g) a b)
    (ax : b.isAxiom) : reports a b :=
  transitive_audit (step g) (fun x => x.isAxiom) reports
    (fun _ _ e => (edge_valid h e).2.1)
    (fun _ _ c e => (edge_valid h e).2.2 c) reach ax

theorem clean_has_no_axioms (h : checkGraph g) (reach : Reach (step g) a b)
    (clean : a.axioms = []) : b.isAxiom = false := by
  cases ax : b.isAxiom with
  | false => rfl
  | true =>
    have bad := graph_audited h reach ax
    simp [reports, clean] at bad

-- Self occurrences of an inductive family in its constructor types are
-- allowed. They are never delta edges. Cyclic partial blocks remain opaque.
def earlier (a : Entry) : Bool :=
  a.isPartial || a.deps.all fun i => i < a.index || (a.isFamily && i == a.index)

def checkOrder (g : Graph) : Bool := g.toList.all earlier

def totalDef (g : Graph) (a : Entry) : Prop :=
  a ∈ g.toList ∧ a.isPartial = false ∧ a.isFamily = false ∧ a.isAxiom = false

def dependency (g : Graph) (b a : Entry) :=
  totalDef g a ∧ totalDef g b ∧ step g a b

theorem earlier_dependency (h : checkOrder g) (e : dependency g b a) :
    b.index < a.index := by
  have p := List.all_eq_true.mp h a e.1.1
  simp [earlier,e.1.2.1,e.1.2.2.1] at p
  exact p _ e.2.2.2.1

theorem definitions_wf (h : checkOrder g) : WellFounded (dependency g) :=
  Subrelation.wf (fun e => earlier_dependency h e) (measure Entry.index).wf

-- Non-vacuity checks. First validate a cyclic partial group with one axiom.
-- Then erase an audit entry, introduce a total-to-partial edge or expose a partial.
private def control : Graph := #[
  ⟨0, true, false, false, false, false, [1], [2]⟩,
  ⟨1, true, false, false, false, false, [0,3], [2]⟩,
  ⟨2, false, false, false, true, false, [], [2]⟩,
  ⟨3, false, true, false, false, false, [2], [2]⟩]

example : checkOrder control = true := by decide
example : checkOrder (control.modify 3 fun e => { e with deps := [3] }) = false := by decide
example : checkOrder (control.modify 3 fun e => { e with isFamily := true, deps := [3] }) = true := by decide
example : checkOrder (control.modify 2 fun e => { e with deps := [3] }) = false := by decide

example : checkGraph control = true := by decide
example : checkGraph (control.modify 0 fun e => { e with axioms := [] }) = false := by decide
example : checkGraph (control.modify 0 fun e => { e with isPartial := false }) = false := by decide
example : checkGraph (control.modify 1 fun e => { e with transparent := true }) = false := by decide
example : checkGraph (control.modify 3 fun e => { e with deps := [9] }) = false := by decide

end Tautic.Audit
