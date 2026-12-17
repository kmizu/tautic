import Tautic.KernelNumbers

namespace Tautic.Kernel.Vectors
open Term Stage NatExample Indexed

variable {r : Rules} {x y u t a m z s : Term} {i j : Nat} {A : Candidate r}

-- V : N → Type. The field candidate is a parameter of the proof.
def vec (x) := app (ind "V") x
def nil := ctor "V" "Nil"
def cons (k a t) := app (app (app (ctor "V" "Cons") k) a) t

def listData : DataSpec where
  valid v := v = nil ∨ ∃ k a t, v = cons k a t
  child v t := ∃ k a, v = cons k a t

def vectors (A : Candidate r) : Indexed.Family listData Nat where
  accepts i v := match i with
    | 0 => v = nil
    | j+1 => ∃ k a t, v = cons k a t ∧ Number r j k ∧ A.mem a
  projects i v j t := i = j+1 ∧ listData.child v t
  child h := h.2

abbrev Vec (A : Candidate r) := At r (vectors A)

theorem nil_mem : Vec A 0 nil := by
  have a : Data r listData nil := by
    apply Data.construct (xs := []) (f := "V") (n := "Nil")
    · simp
    intro ys p
    cases ys with
    | nil =>
      refine ⟨.inl rfl,?_⟩
      rintro _ ⟨_,_,e⟩
      cases e
    | cons => cases p
  apply Indexed.construct (xs := []) (f := "V") (n := "Nil") a
  intro ys p
  cases ys with
  | nil =>
    refine ⟨rfl,?_⟩
    intro _ _ h
    cases h.1
  | cons => cases p

theorem three {ys} (p : Positive.Many r [x,a,t] ys) :
    ∃ y b u, ys = [y,b,u] ∧ Steps r x y ∧ Steps r a b ∧ Steps r t u := by
  cases ys with
  | nil => cases p
  | cons y ys =>
    cases p with
    | cons q p =>
      cases ys with
      | nil => cases p
      | cons b ys =>
        cases p with
        | cons s p =>
          cases ys with
          | nil => cases p
          | cons u ys =>
            cases p with
            | cons h p =>
              cases ys with
              | nil => exact ⟨_,_,_,rfl,q,s,h⟩
              | cons => cases p

theorem tail_eq {k b} (p : listData.child (cons k b t) u) : t = u := by
  obtain ⟨_,_,e⟩ := p
  simp [cons,app,plain] at e
  exact e.2

theorem cons_mem (k : Number r i x) (m : A.mem a) (v : Vec A i t) :
    Vec A (i+1) (cons x a t) := by
  have h : Data r listData (cons x a t) := by
    apply Data.construct (xs := [x,a,t]) (f := "V") (n := "Cons")
    · simp [k.data.sn,A.sn m,v.data.sn]
    intro ys p
    obtain ⟨y,b,u,rfl,_,_,q⟩ := three p
    refine ⟨.inr ⟨y,b,u,rfl⟩,?_⟩
    intro w e
    have := tail_eq (k := y) (b := b) (t := u) e
    exact this ▸ v.data.steps q
  apply Indexed.construct (xs := [x,a,t]) (f := "V") (n := "Cons") h
  intro ys p
  obtain ⟨y,b,u,rfl,q,s,g⟩ := three p
  refine ⟨⟨y,b,u,rfl,k.steps q,A.steps m s⟩,?_⟩
  intro j w a
  obtain rfl := Nat.succ.inj a.1
  obtain rfl := tail_eq (k := y) (b := b) (t := u) a.2
  exact v.steps g

theorem vec_length (cl : Preserves r) (c : inScope 0 t) (v : Vec A i t) (w : Vec A j t) :
    i = j := by
  obtain ⟨y,s,a,f⟩ := normal_reduct cl v.data.sn c
  have k := head_closed (v.data.steps s) a f
  have p := v.index s k
  have q := w.index s k
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ =>
      obtain ⟨_,_,_,e,_⟩ := q
      change y = nil at p
      rw [p] at e
      cases e
  | succ i =>
    obtain ⟨x,b,u,e,h,_⟩ := p
    subst y
    cases j with
    | zero => cases q
    | succ j =>
      obtain ⟨z,l,g,e,hz,_⟩ := q
      simp [cons,app,plain] at e
      obtain rfl := e.1.1
      exact congrArg Nat.succ (number_unique cl
        (scope_app.mp (scope_app.mp (scope_app.mp a).1).1).2 h hz)

theorem vec_sn (h : SN r x) : SN r (vec x) := by
  induction h with
  | intro x _ ih =>
    constructor
    intro t p
    rcases p.appInv with ⟨z,_⟩ | ⟨_,_,e,_⟩ | ⟨_,s,_⟩ | ⟨_,s,rfl⟩
    · cases z
    · cases e
    · rcases s.nodeInv with a | ⟨_,_,a⟩
      · exact False.elim (a.active trivial)
      · cases a
    · exact ih _ s

def buildMotive := lam nat (vec (var 0))
def buildStep := lam nat (lam (vec (var 0)) (cons (var 1) (intLit 0) (var 0)))
def build := NaturalRec.recFn buildMotive nil buildStep

theorem build_step (ok : Stable r) (h : Number r i x) (v : Vec (.top r) i t) :
    Vec (.top r) (i+1) (app (app buildStep x) t) := by
  let C := fiber r (vectors (.top r)) (i+1)
  apply (Model.arrow (fiber r (vectors (.top r)) i) C).beta ok nat_sn h.data.sn _ _ v
  intro y sy
  simp only [inst,lam,sub_node,plain,bindOne,List.map_cons,List.map_nil,lift_zero,vec,sub_app]
  change C.mem (app (lam (vec x) (subst (lift 1 (replace [x])) (cons (var 1) (intLit 0) (var 0)))) y)
  apply C.beta ok (vec_sn h.data.sn) (At.data sy).sn
  rw [Model.inst_lift]
  simp only [cons,sub_app]
  exact cons_mem (A := .top r) h (a := intLit 0) (passive_sn trivial (by simp)) sy

theorem build_mem (ok : Stable r) (n : r.parameters "N" = some 0)
    (h : Number r i x) : Vec (.top r) i (app build x) := by
  have sm : SN r (app buildMotive (var 0)) := by
    apply (Candidate.top r).beta ok nat_sn (var_sn 0)
    exact vec_sn (var_sn 0)
  apply dependent ok n (fiber r (vectors (.top r))) _ _ _ sm
    (z := nil) (s := buildStep) nil_mem (fun _ _ p _ q => build_step ok p q) h
  all_goals simp [buildMotive,buildStep,nat,vec,nil,cons,intLit,ind,ctor,lam,app,plain,bindOne,inScope]

theorem build_closed (i) : inScope 0 (app build (numeral i)) := by
  have h : inScope 0 (numeral i) := by
    induction i with
    | zero => simp [numeral,zero,ctor,inScope]
    | succ _ ih => exact scope_app.mpr ⟨by simp [ctor,inScope],ih⟩
  refine scope_app.mpr ⟨?_,h⟩
  simp [build,NaturalRec.recFn,NaturalRec.recType,NaturalRec.recBody,NaturalRec.stepArm,
    arms,buildMotive,buildStep,nat,vec,nil,cons,intLit,ind,ctor,lam,app,plain,bindOne,inScope,
    pi,fix,casesOn]

theorem build_length (ok : Stable r) (n : r.parameters "N" = some 0)
    (cl : Preserves r) (i) :
    SN r (app build (numeral i)) ∧ ∀ j, Vec (.top r) j (app build (numeral i)) ↔ i = j := by
  have h := build_mem ok n (number_numeral i)
  exact ⟨h.data.sn,fun j => ⟨vec_length cl (build_closed i) h,fun e => e ▸ h⟩⟩

end Tautic.Kernel.Vectors
