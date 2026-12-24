import Tautic.Guards
namespace Tautic.Blocks

-- Values of types that are declared together. `Member` ranges over the types of
-- the block and the instances of the containers in which they are nested, so
-- `Rose[A]` and `List[Rose[A]]` are two members of one block.
structure Block where
  Member : Type
  Shape : Member → Type
  Position : (m : Member) → Shape m → Type
  target : (m : Member) → (s : Shape m) → Position m s → Member

inductive Tree (B : Block) : B.Member → Type where
  | node {m} (s : B.Shape m) (fields : (p : B.Position m s) → Tree B (B.target m s p)) : Tree B m

abbrev Value (B : Block) := (m : B.Member) × Tree B m

-- The field of a constructor, or its result when the field is a function.
inductive Child (B : Block) : Value B → Value B → Prop where
  | field {m} (s : B.Shape m) (fields) (p : B.Position m s) :
      Child B ⟨B.target m s p, fields p⟩ ⟨m, .node s fields⟩

theorem child_wf (B : Block) : WellFounded (Child B) := by
  suffices ∀ m (t : Tree B m), Acc (Child B) ⟨m, t⟩ from ⟨fun ⟨m, t⟩ => this m t⟩
  intro m t
  induction t with
  | node s fields ih =>
    constructor
    rintro _ ⟨⟩
    exact ih _

-- Calls between the functions of a recursive block end, even when they
-- decrease on different members of the block of types.
theorem calls_wf (B : Block) : WellFounded (Guards.call (Child B)) :=
  Guards.calls_wf (child_wf B)

-- `enum Rose[A] { case Node(value: A, children: List[Rose[A]]) }`
inductive RoseMember where | rose | list

def rose (A : Type) : Block where
  Member := RoseMember
  Shape | .rose => A | .list => Bool
  Position
    | .rose, _ => Unit
    | .list, cons => { _p : Bool // cons = true }
  target
    | .rose, _, _ => .list
    | .list, _, p => if p.1 then .rose else .list

example (A : Type) : WellFounded (Child (rose A)) := child_wf _

end Tautic.Blocks
