import Tautic.KernelBlockStep

namespace Tautic.Kernel
open Term

variable {r : Rules} {d : DataSpec} {h b x : Term} {k : Nat} {xs : Terms}

-- Expansion at a guarded spine. Reductions of stored types, stored bodies,
-- unused arguments and all members of a mutual block are allowed here.
theorem Block.expand (C : Candidate r) (ok : Stable r)
    (p : Block h k b) (head : SN r h) (args : EdgesSN r (xs.map plain))
    (sel : xs[k]? = some x) (guard : Data r d x) (val : C.mem (apps b xs)) :
    C.mem (apps h xs) := by
  induction head generalizing b xs x with
  | intro h _ ih =>
    generalize eq : xs.map plain = es at args
    induction args generalizing xs x with
    | intro es sub smaller =>
      subst es
      apply C.expand (p.neutral sel guard)
      intro v s
      rcases p.step_inv s with ⟨rfl,_⟩ | ⟨g,e,rfl⟩ | ⟨ys,q,rfl⟩
      · exact val
      · obtain ⟨c,hc,t⟩ := p.step ok e
        exact ih g e hc (.intro _ sub) sel guard (C.steps val (t.apps_of xs))
      · have a := (Parallel.refl _).step q
        obtain ⟨y,sy,u⟩ := a.atArg sel
        exact smaller _ q sy (guard.steps u) (C.steps val (a.args b)) rfl

-- An index can designate the selected function, all of its parameters,
-- indices and the motive at this particular call. Calls may have different
-- decreasing argument positions and different result interpretations.
structure Call (r : Rules) where
  head : Term
  unfolded : Term
  args : Terms
  index : Nat
  guard : Term
  result : Candidate r

structure Admissible (r : Rules) (d : DataSpec) (c : Call r) : Prop where
  block : Block c.head c.index c.unfolded
  head : SN r c.head
  arguments : ∀ x ∈ c.args, SN r x
  selected : c.args[c.index]? = some c.guard
  data : Data r d c.guard

def Realized (c : Call r) := c.result.mem (apps c.head c.args)

theorem mutual_recursion {ι : Type} (ok : Stable r)
    (calls : ι → Call r) (ready : ∀ i, Admissible r d (calls i))
    (body : ∀ i, (∀ j, Smaller r d (calls j).guard (calls i).guard → Realized (calls j)) →
      (calls i).result.mem (apps (calls i).unfolded (calls i).args))
    (i : ι) : Realized (calls i) := by
  suffices ∀ t, Data r d t → ∀ j, (calls j).guard = t → Realized (calls j) from
    this _ (ready i).data i rfl
  intro t ht
  apply Data.recursor _ ht
  intro t _ ih j he
  subst t
  have c := ready j
  have args : EdgesSN r ((calls j).args.map plain) :=
    edges_sn (by simpa [List.forall_mem_map] using c.arguments)
  exact c.block.expand _ ok c.head args c.selected c.data
    (body j (fun k h => ih _ h k rfl))

theorem mutual_sn {ι : Type} (ok : Stable r)
    (calls : ι → Call r) (ready : ∀ i, Admissible r d (calls i))
    (body : ∀ i, (∀ j, Smaller r d (calls j).guard (calls i).guard → Realized (calls j)) →
      (calls i).result.mem (apps (calls i).unfolded (calls i).args))
    (i : ι) : SN r (apps (calls i).head (calls i).args) :=
  (calls i).result.sn (mutual_recursion ok calls ready body i)

end Tautic.Kernel
