import Tautic.KernelPositive

namespace Tautic.Kernel.Stage
open Term

variable {r : Rules} {d : DataSpec} {x y z t h b : Term} {xs ys : Terms} {k : Nat}

theorem compose {es fs gs} (p : Parallel r es fs) (q : Parallel r fs gs) :
    Parallel r es gs := by
  induction p generalizing gs with
  | nil => exact q
  | cons s _ ih =>
    cases q with
    | cons t h => exact .cons (s.trans t) (ih h)

-- A stage records the constructor forms that can occur at smaller sizes.
-- A fresh variable is available at every stage, even the empty stage.
structure Bound (r : Rules) (d : DataSpec) where
  allow : Term → Prop
  down : ∀ {v u}, allow v → Smaller r d u v → allow u
  steps : ∀ {v u}, allow v → Steps r v u → allow u

variable {U : Bound r d}

def Below (U : Bound r d) (t : Term) :=
  Data r d t ∧ ∀ ⦃v⦄, Steps r t v → Constructor v → U.allow v

def Next (U : Bound r d) (t : Term) :=
  Data r d t ∧ ∀ ⦃u⦄, Smaller r d u t → Below U u

theorem Below.steps (p : Below U x) (s : Steps r x y) : Below U y :=
  ⟨p.1.steps s,fun _ u => p.2 (s.trans u)⟩

theorem Below.next (p : Below U x) : Next U x := by
  refine ⟨p.1,?_⟩
  rintro y ⟨v,s,c,a⟩
  exact ⟨p.1.smaller ⟨_,s,c,a⟩,
    fun _ u _ => U.steps (U.down (p.2 s c) ⟨_,.refl,c,a⟩) u⟩

theorem Next.steps (p : Next U x) (s : Steps r x y) : Next U y := by
  refine ⟨p.1.steps s,?_⟩
  rintro z ⟨v,q,c,h⟩
  exact p.2 ⟨v,s.trans q,c,h⟩

def small (U : Bound r d) : Candidate r where
  mem := Below U
  sn p := p.1.sn
  reduce p s := p.steps (.tail .refl s)
  expand n k := by
    refine ⟨.expand n (fun s => (k s).1),?_⟩
    intro v u c
    cases u with
    | refl => exact False.elim (n.noData c.data)
    | tail p s =>
      obtain ⟨_,a,b⟩ := p.first s
      exact (k a).2 b c

def large (U : Bound r d) : Candidate r where
  mem := Next U
  sn p := p.1.sn
  reduce p s := p.steps (.tail .refl s)
  expand n k := by
    refine ⟨.expand n (fun s => (k s).1),?_⟩
    rintro y ⟨v,u,c,a⟩
    cases u with
    | refl => exact False.elim (n.noData c.data)
    | tail p s =>
      obtain ⟨_,e,q⟩ := p.first s
      exact (k e).2 ⟨_,q,c,a⟩

def below (r : Rules) (d : DataSpec) (x : Term) : Bound r d where
  allow v := ∃ y, Relation.TransGen (Smaller r d) y x ∧ Steps r y v
  down := by
    rintro v u ⟨y,s,e⟩ ⟨w,p,c,a⟩
    exact ⟨u,(Relation.TransGen.single (show Smaller r d u y from ⟨w,e.trans p,c,a⟩)).trans s,.refl⟩
  steps := by
    rintro v u ⟨y,s,e⟩ q
    exact ⟨y,s,e.trans q⟩

theorem data_next (p : Data r d x) : Next (below r d x) x :=
  ⟨p,fun y h => ⟨p.smaller h,fun _ q _ => ⟨y,.single h,q⟩⟩⟩

theorem descendant (p : Data r d x) (s : Relation.TransGen (Smaller r d) y x) :
    Data r d y := by
  induction s with
  | single h => exact p.smaller h
  | tail _ h ih => exact ih (p.smaller h)

-- If the guard never becomes a constructor, none of the possible
-- reductions can unfold this block. Otherwise it suffices to know the
-- result at each constructor spine. Stored code can reduce at any time.
theorem when_constructor (C : Candidate r) (ok : Stable r)
    (p : Block h k b) (head : SN r h) (args : EdgesSN r (xs.map plain))
    (sel : xs[k]? = some x) (guard : Data r d x)
    (val : ∀ ys y, Positive.Many r xs ys → ys[k]? = some y → Constructor y →
      C.mem (apps h ys)) : C.mem (apps h xs) := by
  induction head generalizing b xs x with
  | intro h _ ih =>
    generalize eq : xs.map plain = es at args
    induction args generalizing xs x with
    | intro es sub smaller =>
      subst es
      apply C.expand (p.neutral sel guard)
      intro v s
      rcases p.step_inv s with ⟨rfl,y,hy,c⟩ | ⟨g,e,rfl⟩ | ⟨ys,q,rfl⟩
      · exact C.reduce (val xs y (.refl _) hy c) (.root (p.unfold_step hy c))
      · obtain ⟨c,hc,_⟩ := p.step ok e
        exact ih g e hc (.intro _ sub) sel guard (fun us z a l hz =>
          C.steps (val us z a l hz) ((Steps.tail .refl e).apps_of us))
      · have a := (Parallel.refl _).step q
        obtain ⟨y,sy,u⟩ := a.atArg sel
        apply smaller _ q sy (guard.steps u) _ rfl
        intro us z e l hz
        exact val us z (compose a e) l hz

end Tautic.Kernel.Stage
