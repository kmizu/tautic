import Tautic.KernelVectorSize
import Tautic.KernelTranslate

namespace Tautic.Kernel.Vectors
open Term NatExample Stage
variable {r : Rules} {x y z k a t : Term}

abbrev N (r) := Data.candidate r spec
abbrev V (r) := Data.candidate r listData


-- A separate interpretation used only when linking into arbitrary
-- dependent consumers. It forgets the length, keeping the shape.
theorem empty_data : Data r listData nil :=
  (nil_mem (A := .top r)).data

theorem cons_data (hk : SN r k) (ha : SN r a) (ht : Data r listData t) :
    Data r listData (cons k a t) := by
  apply Data.construct (xs := [k,a,t]) (f := "V") (n := "Cons")
  · simp [hk,ha,ht.sn]
  intro ys p
  obtain ⟨y,b,u,rfl,_,_,q⟩ := three p
  refine ⟨.inr ⟨y,b,u,rfl⟩,?_⟩
  intro w e
  obtain rfl := tail_eq (k := y) (b := b) (t := u) e
  exact ht.steps q

theorem build_data (ok : Stable r) (n : r.parameters "N" = some 0) :
    (Model.arrow (N r) (V r)).mem build := by
  have step : NaturalRec.StepAt (r := r) (fun _ => V r) buildStep := by
    intro x h t v
    apply (Model.arrow (V r) (V r)).beta ok nat_sn h.sn _ _ v
    intro y sy
    simp only [inst,lam,sub_node,plain,bindOne,List.map_cons,List.map_nil,lift_zero,vec,sub_app]
    change (V r).mem (app (lam (vec x) (subst (lift 1 (replace [x]))
      (cons (var 1) (intLit 0) (var 0)))) y)
    apply Candidate.beta _ ok (vec_sn h.sn) ((V r).sn sy)
    rw [Model.inst_lift]
    simp only [cons,sub_app]
    exact cons_data (k := x) (a := intLit 0) h.sn (passive_sn trivial (by simp)) sy
  have sm : SN r (app buildMotive (var 0)) := by
    apply (Candidate.top r).beta ok nat_sn (var_sn 0)
    exact vec_sn (var_sn 0)
  intro x h
  apply NaturalRec.recursion ok n (P := fun _ => V r) (fun _ _ _ _ => rfl) _ _ _
    sm (z := nil) empty_data step h
  all_goals simp [buildMotive,buildStep,nat,vec,nil,cons,intLit,ind,ctor,lam,app,plain,bindOne,inScope]

abbrev Requests (r : Rules) := {k // SN r k} × {v // Data r listData v}

def unindexed (r : Rules) : Telescope r listData (Requests r) where
  slot _ := 0
  pos _ := 1
  code _ := sizeBody
  args p := [p.1.val,p.2.val]
  guard p := p.2.val
  result _ := N r
  sel _ := rfl
  good p := p.2.property
  sn p := by simp [p.1.property,p.2.property.sn]
  stable := by
    rintro ⟨⟨k,p⟩,v,h⟩ ys q
    obtain ⟨ks,vs,rfl,q,s⟩ := Positive.many_parts (ps := [k]) (xs := [v]) q
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (Positive.many_len q).symm
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (Positive.many_len s).symm
    cases q with
    | cons a _ =>
      cases s with
      | cons b _ => exact ⟨⟨⟨j,sn_steps p a⟩,u,h.steps b⟩,rfl,rfl,rfl,rfl⟩

theorem covered (ar : r.parameters "V" = some 0) (b) :
    Covered r listData "V" (branchesFor b) := by
  intro t _ h
  rcases h with rfl | ⟨k,a,w,rfl⟩
  · exact ⟨[],zero,[],"Nil",rfl,ar,rfl⟩
  · exact ⟨[k,a,w],b,[],"Cons",rfl,ar,rfl⟩

theorem first_sn (h : SN r (cons k a t)) : SN r k := by
  have m := sn_head (t := app (ctor "V" "Cons") k) (xs := [a,t]) h
  exact sn_child (h := .app) (l := [plain (ctor "V" "Cons")]) (k := 0) (rs := []) m

theorem unindexed_hit {b fs e} (v : r.parameters "V" = some 0)
    (h : Hits r "V" x (branchesFor b) fs e) (p : listData.valid x) :
    (fs = [] ∧ e = zero) ∨
      ∃ k a t, x = cons k a t ∧ fs = [k,a,t] ∧ e = b := by
  obtain ⟨ps,name,rfl,ar,fnd⟩ := h
  rw [v] at ar
  have empty : ps = [] := by simpa using ar.symm
  subst ps
  rcases p with p | ⟨k,a,t,p⟩
  · change apps (ctor "V" name) fs = apps (ctor "V" "Nil") [] at p
    obtain ⟨c,rfl⟩ := apps_inj (by trivial) (by trivial) p
    cases c
    simp [branchesFor] at fnd
    exact .inl ⟨rfl,fnd.symm⟩
  · change apps (ctor "V" name) fs = apps (ctor "V" "Cons") [k,a,t] at p
    obtain ⟨c,rfl⟩ := apps_inj (by trivial) (by trivial) p
    cases c
    simp [branchesFor] at fnd
    exact .inr ⟨k,a,t,rfl,rfl,fnd.symm⟩

theorem unindexed_match (ok : Stable r) (ar : r.parameters "V" = some 0)
    {U : Bound r listData} {σ} (f : Implements (unindexed r) U σ)
    (k : Term) (nx : Next U x) :
    Data r spec (subst (Model.push (Model.push σ k) x) sizeMatch) := by
  let τ := Model.push (Model.push σ k) x
  let arm := subst (lift 3 τ) sizeArm
  have run : ∀ y b t, SN r y → Below U t →
      Data r spec (subst (replace [y,b,t]) arm) := by
    intro y b t p g
    unfold arm
    rw [size_arm]
    exact succ_mem (f ⟨⟨y,p⟩,t,g.1⟩ g)
  have sa : SN r arm := sn_of_sub ok (replace [var 0,var 1,var 2])
    (run _ _ _ (var_sn 0) ((small U).variable_mem 2)).sn
  have sm : SN r sizeMotive := lam_sn nat_sn (lam_sn (vec_sn (var_sn 0)) nat_sn)
  have cm : inScope 0 sizeMotive := by
    simp [sizeMotive,lam,vec,app,nat,ind,plain,bindOne,inScope]
  rw [sizeMatch,sub_cases,sub_closed cm]
  change Data r spec (casesOn "V" [] sizeMotive x (branchesFor arm))
  apply Data.eliminate (N r) ok nx.1 (by simp) sm _ (covered ar arm)
  · intro v fs e s h g
    rcases unindexed_hit ar g h with ⟨rfl,rfl⟩ | ⟨y,b,t,rfl,rfl,rfl⟩
    · exact zero_mem
    · exact run y b t (first_sn (sn_steps nx.1.sn s))
        (nx.2 ⟨_,s,⟨"V","Cons",[y,b,t],rfl⟩,y,b,rfl⟩)
  · simp [branchesFor,sa,(zero_mem (r := r)).sn]

theorem size_data (ok : Stable r) (ar : r.parameters "V" = some 0) :
    (Model.arrow (N r) (Model.arrow (V r) (N r))).mem size := by
  have code : Body (unindexed r) := by
    rintro U σ f ⟨⟨k,p⟩,v,h⟩ nx
    change (N r).mem (app (app (subst σ sizeBody) k) v)
    rw [sizeBody,sub_lam]
    apply (Model.arrow (large U) (N r)).beta ok nat_sn p _ v nx
    rw [Model.inst_lift,sub_lam,vec,sub_app]
    intro t ht
    apply Candidate.beta _ ok (vec_sn p) ((large U).sn ht)
    rw [Model.inst_lift]
    exact unindexed_match ok ar f k ht
  have ty : SN r sizeTy := pi_sn nat_sn (pi_sn (vec_sn (var_sn 0)) nat_sn)
  intro k hk x hx
  exact single ok code ty (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ⟨⟨k,(N r).sn hk⟩,x,hx⟩

end Tautic.Kernel.Vectors
