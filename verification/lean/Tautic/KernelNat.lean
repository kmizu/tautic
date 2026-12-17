import Tautic.KernelRecursion

namespace Tautic.Kernel.NatExample
open Term

def nat := ind "N"
def zero := ctor "N" "Z"
def succ (x) := app (ctor "N" "S") x
def spec : DataSpec :=
  ⟨fun v => v = zero ∨ ∃ x, v = succ x,fun v x => v = succ x⟩

variable {r : Rules} {x y : Term}

theorem zero_mem : Data r spec zero := by
  apply Data.construct (xs := []) (f := "N") (n := "Z")
  · simp
  intro ys p
  cases ys with
  | nil =>
    refine ⟨.inl rfl,?_⟩
    intro x e
    change zero = succ x at e
    cases e
  | cons => cases p

theorem succ_mem (h : Data r spec x) : Data r spec (succ x) := by
  apply Data.construct (xs := [x]) (f := "N") (n := "S")
  · simpa using h.sn
  intro ys p
  cases ys with
  | nil => cases p
  | cons y ys =>
    cases p with
    | cons s q =>
      cases ys with
      | cons => cases q
      | nil =>
        refine ⟨.inr ⟨y,rfl⟩,?_⟩
        intro z e
        change succ y = succ z at e
        simp [succ,app,plain] at e
        exact e ▸ h.steps s

def numeral : Nat → Term
  | 0 => zero
  | i+1 => succ (numeral i)

theorem numeral_mem (i) : Data r spec (numeral i) := by
  induction i with
  | zero => exact zero_mem
  | succ _ ih => exact succ_mem ih

theorem pred_smaller (s : Steps r x (succ y)) : Smaller r spec y x :=
  ⟨_,s,⟨"N","S",[y],rfl⟩,rfl⟩

theorem nat_sn : SN r nat := passive_sn trivial (by simp)

def motive := lam nat nat
def arms (z arm : Term) : List Branch := [("Z",0,z),("S",1,arm)]
def branches := arms zero
def split (t arm : Term) := casesOn "N" [] motive t (branches arm)

theorem cover (z) (n : r.parameters "N" = some 0) (arm) :
    Covered r spec "N" (arms z arm) := by
  intro t _ h
  rcases h with rfl | ⟨x,rfl⟩
  · exact ⟨[],z,[],"Z",rfl,n,rfl⟩
  · exact ⟨[x],arm,[],"S",rfl,n,rfl⟩

theorem hit {z arm b fields t} (h : Hits r "N" t (arms z arm) fields b)
    (n : r.parameters "N" = some 0) :
    (t = zero ∧ fields = [] ∧ b = z) ∨ (∃ y, t = succ y ∧ fields = [y] ∧ b = arm) := by
  obtain ⟨ps,name,rfl,arity,found⟩ := h
  rw [n] at arity
  have empty : ps = [] := by simpa using arity.symm
  subst ps
  by_cases z : name = "Z"
  · subst name
    simp [arms] at found
    have q : fields = [] := by simpa using found.1.symm
    exact .inl ⟨by rw [q]; rfl,q,found.2.symm⟩
  by_cases s : name = "S"
  · subst name
    simp [arms] at found
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp found.1.symm
    exact .inr ⟨y,rfl,rfl,found.2.symm⟩
  · have hz : "Z" ≠ name := Ne.symm z
    have hs : "S" ≠ name := Ne.symm s
    simp [arms,hz,hs] at found

theorem eliminate (ok : Stable r) (n : r.parameters "N" = some 0)
    {arm} (scrut : Data r spec x) (sa : SN r arm)
    (recCall : ∀ y, Smaller r spec y x → Data r spec (inst arm y)) :
    Data r spec (split x arm) := by
  apply Data.eliminate (Data.candidate r spec) ok scrut (by simp)
    (lam_sn nat_sn nat_sn) _ (cover zero n arm)
  · intro v fields b p _ h
    rcases hit h n with ⟨rfl,rfl,rfl⟩ | ⟨y,rfl,rfl,rfl⟩
    · exact zero_mem
    · exact recCall y (pred_smaller p)
  · simp [arms,(zero_mem (r := r)).sn,sa]

theorem var_data (i : Nat) : Data r spec (var i) :=
  (Data.candidate r spec).variable_mem i

theorem var_stuck (i : Nat) (s : Steps r (var i) x) : x = var i := by
  cases s with
  | refl => rfl
  | tail p h =>
    obtain ⟨_,u,_⟩ := p.first h
    exact False.elim (no_var_step _ u)

theorem var_small (i) : ¬ Smaller r spec x (var i) := by
  rintro ⟨v,s,c,_⟩
  have e := var_stuck i s
  rw [e] at c
  have := c.data
  simp [dataHead] at this

theorem at_free (ok : Stable r) {k b} (block : Block x 0 b) (a : SN r x) :
    SN r (app x (var k)) := by
  induction a generalizing b with
  | intro x _ ih =>
    constructor
    intro y s
    rcases block.step_inv (xs := [var k]) s with ⟨_,u,sel,c⟩ | ⟨g,h,rfl⟩ | ⟨ys,p,_⟩
    · cases sel
      have := c.data
      simp [dataHead] at this
    · obtain ⟨_,p,_⟩ := block.step ok h
      exact ih g h p
    · generalize eq : ys.map plain = cs at p
      cases p with
      | head s => exact False.elim (no_var_step _ s)
      | tail q => cases q

def ty := pi nat nat
def body (j : Nat) := lam nat (split (var 0) (app (var (j+2)) (var 0)))
def countdown := fix 0 ty (body 0)
def run (next : Term) := lam nat (split (var 0) (app next (var 0)))

theorem body_sn (ok : Stable r) (n : r.parameters "N" = some 0) (j) : SN r (body j) := by
  have f := ((Candidate.top r).product (fun _ _ => .top r) (by intros; rfl)).variable_mem (j+2)
  exact lam_sn nat_sn (eliminate ok n (var_data 0) (arm := app (var (j+2)) (var 0))
    (f _ (var_sn 0)) (fun _ h => False.elim (var_small _ h))).sn

theorem countdown_block : Block countdown 0 (run countdown) :=
  Block.single 0 ty (body 0)

theorem run_inst {next} (closed : inScope 0 next) :
    inst (split (var 0) (app next (var 0))) x = split x (app next (var 0)) := by
  unfold inst split
  rw [sub_cases]
  have h : subst (lift 1 (replace [x])) (app next (var 0)) = app next (var 0) := by
    rw [sub_app, sub_closed closed]; rfl
  simp only [branches,arms,List.map_cons,List.map_nil,subBranch,h]
  rfl

theorem calls_mem (ok : Stable r) (n : r.parameters "N" = some 0)
    {ι : Type} (fn : ι → Term) (next : ι → ι)
    (blk : ∀ i, Block (fn i) 0 (run (fn (next i))))
    (closed : ∀ i, inScope 0 (fn i)) (sn : ∀ i, SN r (fn i))
    (i : ι) (hx : Data r spec x) : Data r spec (app (fn i) x) := by
  let calls := fun (p : ι × {u // Data r spec u}) =>
    Call.mk (fn p.1) (run (fn (next p.1))) [p.2.val] 0 p.2.val (Data.candidate r spec)
  have ready : ∀ p, Admissible r spec (calls p) := by
    rintro ⟨j,u,hu⟩
    exact ⟨blk j,sn j,by simpa [calls] using hu.sn,rfl,hu⟩
  apply mutual_recursion ok calls ready _ (i,⟨x,hx⟩)
  rintro ⟨j,u,hu⟩ ih
  change Data r spec (app (run (fn (next j))) u)
  apply (Data.candidate r spec).beta ok nat_sn hu.sn
  rw [run_inst (closed _)]
  apply eliminate ok n hu (at_free ok (blk _) (sn _))
  intro y sy
  unfold inst
  rw [sub_app,sub_closed (closed _)]
  exact ih (next j,⟨y,hu.smaller sy⟩) sy

theorem countdown_mem (ok : Stable r) (n : r.parameters "N" = some 0) (hx : Data r spec x) :
    Data r spec (app countdown x) := by
  apply calls_mem ok n (fun _ : Unit => countdown) id (fun _ => countdown_block) _ _ () hx
  · intro _
    simp [countdown,fix,ty,pi,nat,body,lam,split,casesOn,branches,arms,zero,ctor,
      motive,ind,app,plain,bindOne,inScope]
  · exact fun _ => fix_sn _ (pi_sn nat_sn nat_sn) (body_sn ok n _)

def defs : List Member := [(0,ty,body 0),(0,ty,body 1)]
def alternate (i : Bool) := group defs (if i then 1 else 0)

theorem alternate_block (i) : Block (alternate i) 0 (run (alternate (!i))) := by
  cases i with
  | false => exact Block.many (ds := defs) (i := 0) (a := ty) (b := body 0) rfl
  | true => exact Block.many (ds := defs) (i := 1) (a := ty) (b := body 1) rfl

theorem alternate_mem (ok : Stable r) (n : r.parameters "N" = some 0) (i)
    (hx : Data r spec x) : Data r spec (app (alternate i) x) := by
  apply calls_mem ok n alternate Bool.not alternate_block _ _ i hx
  · intro j
    rw [alternate,scope_group]
    simp [defs,ty,pi,nat,body,lam,split,casesOn,branches,arms,zero,ctor,
      motive,ind,app,plain,bindOne,inScope]
  · intro j
    apply group_sn
    have a := pi_sn (nat_sn (r := r)) nat_sn
    simp [defs,ty,a,body_sn ok n]

theorem total (ok : Stable r) (n : r.parameters "N" = some 0) (i : Nat) :
    SN r (app countdown (numeral i)) ∧
    ∀ j, SN r (app (alternate j) (numeral i)) :=
  ⟨(countdown_mem ok n (numeral_mem i)).sn,
   fun j => (alternate_mem ok n j (numeral_mem i)).sn⟩

end Tautic.Kernel.NatExample
