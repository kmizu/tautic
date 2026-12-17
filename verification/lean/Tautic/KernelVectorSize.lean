import Tautic.KernelVectors

namespace Tautic.Kernel.Vectors
open Term Stage NatExample Indexed

variable {r : Rules} {x y u t a m z s : Term} {i j : Nat} {A : Candidate r}

def sizeTy := pi nat (pi (vec (var 0)) nat)
def sizeMotive := lam nat (lam (vec (var 0)) nat)
def sizeArm := succ (app (app (var 5) (var 2)) (var 0))
def branchesFor (b : Term) : List Branch := [("Nil",0,zero),("Cons",3,b)]
def sizeMatch := casesOn "V" [] sizeMotive (var 0) (branchesFor sizeArm)
def sizeBody := lam nat (lam (vec (var 0)) sizeMatch)
def size := fix 1 sizeTy sizeBody

abbrev Inputs (A : Candidate r) := Σ i, {x // Number r i x} × {v // Vec A i v}

def calls (A : Candidate r) : Telescope r listData (Inputs A) where
  slot _ := 0
  pos _ := 1
  code _ := sizeBody
  args p := [p.2.1.val,p.2.2.val]
  guard p := p.2.2.val
  result p := fiber r numbers p.1
  sel _ := rfl
  good p := p.2.2.property.data
  sn p := by simp [p.2.1.property.data.sn,p.2.2.property.data.sn]
  stable := by
    rintro ⟨i,⟨k,hk⟩,v,hv⟩ ys p
    cases ys with
    | nil => cases p
    | cons l ys =>
      cases p with
      | cons h p =>
        cases ys with
        | nil => cases p
        | cons t ys =>
          cases p with
          | cons q e =>
            cases ys with
            | cons => cases e
            | nil => exact ⟨⟨i,⟨l,hk.steps h⟩,t,hv.steps q⟩,rfl,rfl,rfl,rfl⟩

theorem coverage (v : r.parameters "V" = some 0) (i b) :
    Covered r (only (vectors A) i) "V" (branchesFor b) := by
  intro t _ h
  rcases h.1 with rfl | ⟨k,a,w,rfl⟩
  · exact ⟨[],zero,[],"Nil",rfl,v,rfl⟩
  · exact ⟨[k,a,w],b,[],"Cons",rfl,v,rfl⟩

theorem vector_hit {b fs e} (v : r.parameters "V" = some 0)
    (h : Hits r "V" x (branchesFor b) fs e) (p : (vectors A).accepts i x) :
    (i = 0 ∧ fs = [] ∧ e = zero) ∨
    ∃ j k a t, i = j+1 ∧ x = cons k a t ∧ Number r j k ∧ fs = [k,a,t] ∧ e = b := by
  obtain ⟨ps,name,rfl,ar,fnd⟩ := h
  rw [v] at ar
  have empty : ps = [] := by simpa using ar.symm
  subst ps
  cases i with
  | zero =>
    change apps (ctor "V" name) fs = apps (ctor "V" "Nil") [] at p
    obtain ⟨c,rfl⟩ := apps_inj (by trivial) (by trivial) p
    cases c
    simp [branchesFor] at fnd
    exact .inl ⟨rfl,rfl,fnd.symm⟩
  | succ i =>
    obtain ⟨k,a,u,eq,hk,_⟩ := p
    change apps (ctor "V" name) fs = apps (ctor "V" "Cons") [k,a,u] at eq
    obtain ⟨c,rfl⟩ := apps_inj (by trivial) (by trivial) eq
    cases c
    simp [branchesFor] at fnd
    exact .inr ⟨i,k,a,u,rfl,rfl,hk,rfl,fnd.symm⟩

theorem size_arm (σ : Sub) (k b t : Term) :
    subst (replace [k,b,t]) (subst (lift 3 σ) sizeArm) =
      succ (app (app (σ 2) k) t) := by
  simp only [sizeArm,succ,sub_app]
  have e : subst (replace [k,b,t]) (subst (lift 3 σ) (var 5)) = σ 2 :=
    replace_shift [k,b,t] (σ 2)
  rw [e]
  rfl

theorem size_match (ok : Stable r) (ar : r.parameters "V" = some 0)
    {U : Bound r listData} {σ} (f : Implements (calls A) U σ)
    (k : Term) (h : Vec A i x) (nx : Next U x) :
    Number r i (subst (Model.push (Model.push σ k) x) sizeMatch) := by
  let τ := Model.push (Model.push σ k) x
  let arm := subst (lift 3 τ) sizeArm
  have run : ∀ j y b t, Number r j y → Vec A j t → Below U t →
      Number r (j+1) (subst (replace [y,b,t]) arm) := by
    intro j y b t p q g
    unfold arm
    rw [size_arm]
    exact number_succ (f ⟨j,⟨y,p⟩,t,q⟩ g)
  have sa : SN r arm := sn_of_sub ok (replace [var 0,var 1,var 2])
    (run 0 (var 0) (var 1) (var 2) ((fiber r numbers 0).variable_mem 0)
      ((fiber r (vectors A) 0).variable_mem 2) ((small U).variable_mem 2)).data.sn
  have sm : SN r sizeMotive := lam_sn nat_sn (lam_sn (vec_sn (var_sn 0)) nat_sn)
  have cm : inScope 0 sizeMotive := by
    simp [sizeMotive,lam,vec,app,nat,ind,plain,bindOne,inScope]
  have cz : inScope 0 zero := by simp [zero,ctor,inScope]
  rw [sizeMatch,sub_cases,sub_closed cm]
  change Number r i (casesOn "V" [] sizeMotive x (branchesFor arm))
  apply Indexed.eliminate (fiber r numbers i) ok h nx (by simp) sm _ (coverage ar _ arm)
  · intro v fs e _ _ a g pr
    rcases vector_hit ar g a with ⟨rfl,rfl,rfl⟩ | ⟨j,y,b,t,rfl,rfl,p,rfl,rfl⟩
    · rw [sub_closed cz]
      exact number_zero
    · obtain ⟨q,l⟩ := pr j t ⟨rfl,y,b,rfl⟩
      exact run j y b t p q l
  · simp [branchesFor,sa,(zero_mem (r := r)).sn]

def both (C D : Candidate r) : Candidate r where
  mem x := C.mem x ∧ D.mem x
  sn p := C.sn p.1
  reduce p a := ⟨C.reduce p.1 a,D.reduce p.2 a⟩
  expand n k := ⟨C.expand n (fun a => (k a).1),D.expand n (fun a => (k a).2)⟩

theorem size_body (ok : Stable r) (ar : r.parameters "V" = some 0) : Body (calls A) := by
  rintro U σ f ⟨i,⟨k,p⟩,v,h⟩ nx
  let V := both (fiber r (vectors A) i) (large U)
  let C := fiber r numbers i
  change C.mem (app (app (subst σ sizeBody) k) v)
  have l (ρ : Sub) (a t : Term) :
      subst ρ (lam a t) = lam (subst ρ a) (subst (lift 1 ρ) t) := by
    simp [lam,sub_node,plain,bindOne,lift_zero]
  rw [sizeBody,l]
  apply (Model.arrow V C).beta ok nat_sn p.data.sn _ v ⟨h,nx⟩
  rw [Model.inst_lift,l,vec,sub_app]
  intro t ht
  apply C.beta ok (vec_sn p.data.sn) (V.sn ht)
  rw [Model.inst_lift]
  exact size_match ok ar f k ht.1 ht.2

theorem size_mem (ok : Stable r) (ar : r.parameters "V" = some 0)
    (h : Number r i x) (k : Vec A i t) :
    Number r i (app (app size x) t) := by
  have ty : SN r sizeTy := pi_sn nat_sn (pi_sn (vec_sn (var_sn 0)) nat_sn)
  exact single ok (size_body (A := A) ok ar) ty
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ⟨i,⟨x,h⟩,t,k⟩

def roundTrip (x : Term) := app (app size x) (app build x)

theorem round_trip (ok : Stable r) (ar : r.parameters "V" = some 0)
    (n : r.parameters "N" = some 0) (cl : Preserves r) (i) :
    SN r (roundTrip (numeral i)) ∧ Steps r (roundTrip (numeral i)) (numeral i) ∧
    ∀ u, Steps r (roundTrip (numeral i)) u → Irred r u → u = numeral i := by
  have h : Number r i (roundTrip (numeral i)) :=
    size_mem ok ar (number_numeral i) (build_mem ok n (number_numeral i))
  have c : inScope 0 (roundTrip (numeral i)) := by
    have a := build_closed i
    refine scope_app.mpr ⟨scope_app.mpr ⟨?_,(scope_app.mp a).2⟩,a⟩
    simp [size,sizeTy,sizeBody,sizeMatch,sizeMotive,branchesFor,sizeArm,succ,zero,
      vec,app,nat,ctor,ind,pi,lam,fix,casesOn,plain,bindOne,inScope]
  obtain ⟨u,p,q,f⟩ := normal_reduct cl h.data.sn c
  refine ⟨h.data.sn,number_canonical (h.steps p) q f ▸ p,?_⟩
  intro y s nf
  apply number_canonical (h.steps s) _ nf
  clear nf
  induction s with
  | refl => exact c
  | tail _ step ih => exact cl step ih

end Tautic.Kernel.Vectors
