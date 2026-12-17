import Tautic.KernelIndexExpansion
import Tautic.KernelPositive

namespace Tautic.Kernel.Join
open Term Positive

variable {r : Rules} {t u v x y z a b m f : Term} {xs ys ps fs : Terms}
  {h : Head} {k : Nat} {es cs ds : Edges} {bs : List Branch}

def Common (r : Rules) (u v : Term) := ∃ z, Steps r u z ∧ Steps r v z

theorem symm (p : Common r u v) : Common r v u := by
  obtain ⟨z,a,b⟩ := p
  exact ⟨z,b,a⟩

theorem same : Common r t t := ⟨_,.refl,.refl⟩

theorem atBlock (ok : Stable r) (block : Block f k b) (sel : xs[k]? = some x)
    (cx : Constructor x) (q : Step r (apps f xs) v) : Common r (apps b xs) v := by
  rcases block.step_inv q with ⟨rfl,_⟩ | ⟨g,p,rfl⟩ | ⟨ys,p,rfl⟩
  · exact same
  · obtain ⟨u,d,w⟩ := block.step ok p
    exact ⟨_,w.apps_of _,.tail .refl (.root (d.unfold_step sel cx))⟩
  · have m := (Parallel.refl _).step p
    obtain ⟨z,h,s⟩ := m.atArg sel
    obtain ⟨d,c,us,rfl⟩ := cx
    obtain ⟨vs,rfl,_⟩ := ctor_reduct s
    exact ⟨_,m.args b,.tail .refl (.root (block.unfold_step h ⟨_,_,_,rfl⟩))⟩

theorem atBeta (ok : Stable r) (q : Step r (app (lam a b) x) v) :
    Common r (inst b x) v := by
  rcases q.appInv with ⟨c,_⟩ | ⟨_,_,e,rfl⟩ | ⟨z,s,rfl⟩ | ⟨z,s,rfl⟩
  · cases c
  · cases e; exact same
  · rcases s.lamInv with ⟨u,_,rfl⟩ | ⟨u,p,rfl⟩
    · exact ⟨_,.refl,.tail .refl (.root (.beta _ _ _))⟩
    · exact ⟨_,.tail .refl (p.sub ok (replace [x])),.tail .refl (.root (.beta _ _ _))⟩
  · exact ⟨_,steps_inst ok b (.tail .refl s),.tail .refl (.root (.beta _ _ _))⟩

theorem atZeta (ok : Stable r) (q : Step r (letE a x b) v) :
    Common r (inst b x) v := by
  rcases q.letInv with rfl | ⟨_,_,rfl⟩ | ⟨z,s,rfl⟩ | ⟨u,p,rfl⟩
  · exact same
  · exact ⟨_,.refl,.tail .refl (.root (.zeta _ _ _))⟩
  · exact ⟨_,steps_inst ok b (.tail .refl s),.tail .refl (.root (.zeta _ _ _))⟩
  · exact ⟨_,.tail .refl (p.sub ok (replace [x])),.tail .refl (.root (.zeta _ _ _))⟩

theorem atDelta {name} (p : r.unfoldDef name = some b) (q : Step r (const name) v) :
    Common r b v := by
  rcases q.nodeInv with w | ⟨_,_,g⟩
  · rcases w.split with c | o
    · cases c
    · cases o with
      | delta e => rw [p] at e; cases e; exact same
  · cases g

theorem replace_many (p : Many r xs ys) (i : Nat) :
    Steps r (replace xs i) (replace ys i) := by
  have l := many_len p
  unfold replace
  rw [l]
  by_cases e : i < xs.length
  · rw [List.getElem?_eq_getElem (by simpa using e),List.getElem?_eq_getElem (by simpa [← l])]
    rw [List.getElem_reverse,List.getElem_reverse]
    obtain ⟨y,q,s⟩ := p.atArg (List.getElem?_eq_getElem (show xs.length - 1 - i < xs.length by omega))
    rw [List.getElem?_eq_getElem (by omega)] at q
    cases q
    simp only [Option.getD_some,l] at *
    exact s
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
    exact .refl

theorem unique_hit {name us w} (h : Hits r name t bs fs b) (q : Hits r name t bs us w) :
    fs = us ∧ b = w := by
  obtain ⟨ps,i,rfl,n,z⟩ := h
  obtain ⟨qs,j,e,m,p⟩ := q
  obtain ⟨same,args⟩ := apps_inj (by trivial) (by trivial) e
  cases same
  rw [n] at m
  obtain ⟨_,rfl⟩ := List.append_inj args (Option.some.inj m)
  rw [z] at p
  cases p
  exact ⟨rfl,rfl⟩

theorem atMatch {name} (ok : Stable r) (hit : Hits r name t bs fs b)
    (q : Step r (casesOn name ps m t bs) v) :
    Common r (subst (replace fs) b) v := by
  rcases q.nodeInv with w | ⟨vs,rfl,e⟩
  · obtain ⟨us,z,c,rfl⟩ := Root.case_iff.mp w
    obtain ⟨rfl,rfl⟩ := unique_hit hit c
    exact same
  · obtain ⟨qs,n,x,cs,l,names,rfl,st,body⟩ := parallel_cases ((Parallel.refl _).step e)
    obtain ⟨u,⟨params,key,rfl,ar,sel⟩,s⟩ := hit.forward names body
    obtain ⟨ys,rfl,par⟩ := ctor_reduct st
    obtain ⟨args,gs,rfl,a,g⟩ := many_parts par
    rw [many_len a] at ar
    rw [many_len g] at sel
    rw [l,names]
    exact ⟨_,(sub_steps ok b (replace_many g)).trans (s.sub ok (replace gs)),
      .tail .refl (.root (.iota ar sel))⟩


