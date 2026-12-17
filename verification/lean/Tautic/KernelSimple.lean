import Tautic.KernelConstructors

namespace Tautic.Kernel
open Term

variable {r : Rules} {σ : Sub} {f x y z t : Term}

-- Applications headed by an inductive type or constructor are inert.
-- This remains true after any substitution and at every reduct.
inductive Rigid : Term → Prop where
  | family (f) : Rigid (ind f)
  | constructor (f n) : Rigid (ctor f n)
  | more {f} (x) : Rigid f → Rigid (app f x)

theorem Rigid.no_rec (h : Rigid t) : ¬ RecursiveHead t := by
  induction h with
  | family | constructor => intro k; cases k
  | more _ _ ih => intro k; cases k; exact ih (by assumption)

theorem Rigid.parts (h : Rigid f) (s : Step r (app f x) y) :
    (∃ g, Step r f g ∧ y = app g x) ∨ (∃ z, Step r x z ∧ y = app f z) := by
  rcases s.appInv with a | ⟨_,_,e,_⟩ | k
  · exact False.elim (h.no_rec a.1)
  · subst f; cases h
  · exact k

theorem Rigid.step (h : Rigid x) (s : Step r x y) : Rigid y := by
  induction h generalizing y with
  | family | constructor =>
    rcases s.nodeInv with q | ⟨_,_,q⟩
    · exact False.elim (q.active trivial)
    · cases q
  | more _ q ih =>
    rcases q.parts s with ⟨_,a,rfl⟩ | ⟨_,_,rfl⟩
    · exact .more _ (ih a)
    · exact .more _ q

theorem Rigid.apply (h : Rigid f) (p : SN r f) (q : SN r x) : SN r (app f x) := by
  induction p generalizing x with
  | intro f _ ih =>
    induction q with
    | intro x sub ihx =>
      constructor
      intro y s
      rcases h.parts s with ⟨g,a,rfl⟩ | ⟨z,a,rfl⟩
      · exact ih g a (h.step a) (.intro _ sub)
      · exact ihx z a

def rigid : Term → Bool
  | node (.ind _) [] | node (.ctor _ _) [] => true
  | node .app [(0,f),(0,_)] => rigid f
  | _ => false

theorem rigid_sub (h : rigid x) (σ : Sub) : Rigid (subst σ x) := by
  induction x using structural with
  | v => contradiction
  | n tag cs ih =>
    unfold rigid at h
    split at h
    · rename_i eq; cases eq; exact .family _
    · rename_i eq; cases eq; exact .constructor _ _
    · rename_i f a eq
      cases eq
      rw [show node .app [(0,f),(0,a)] = app f a from rfl,sub_app]
      exact .more _ (ih (0,f) (by simp) h)
    · contradiction

def SimpleNode : Head → Edges → Bool
  | .app, [(0,f),(0,_)] => rigid f
  | .sort _, _ | .ind _, _ | .ctor _ _, _ | .pi, _ | .lam, _
  | .intTy, _ | .intLit _, _ | .strTy, _ | .strLit _, _ | .farkas _ _, _
  | .intOp _, _ | .strOp _, _ => true
  | _, _ => false

mutual
  def simple : Term → Bool
    | var _ => true
    | node h cs => SimpleNode h cs && simpleChildren cs
  def simpleChildren : Edges → Bool
    | [] => true
    | e::es => simple e.2 && simpleChildren es
end

theorem simple_parts {cs : Edges} (p : simpleChildren cs) :
    ∀ c ∈ cs, simple c.2 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [simpleChildren,Bool.and_eq_true] at p
    exact List.forall_mem_cons.mpr ⟨p.1,ih p.2⟩

def NormalSub (r : Rules) (σ : Sub) := ∀ i, SN r (σ i)

theorem NormalSub.lifted (ok : Stable r) (h : NormalSub r σ) (k) : NormalSub r (lift k σ) := by
  intro i
  unfold lift
  split
  · exact var_sn _
  · let xs := List.replicate k (var 0)
    apply sn_of_sub ok (replace xs)
    have a := replace_shift xs (σ (i-k))
    rw [show xs.length = k from List.length_replicate] at a
    rw [a]
    exact h _
theorem simple_sn {e : Registry} {δ strings} (ok : Stable (e.rules δ strings))
    (hs : NormalSub (e.rules δ strings) σ) (p : simple t) :
    SN (e.rules δ strings) (subst σ t) := by
  induction t using structural generalizing σ with
  | v => exact hs _
  | n h cs ih =>
    rw [simple,Bool.and_eq_true] at p
    obtain ⟨a,b⟩ := p
    have sub : ∀ c ∈ cs, SN (e.rules δ strings) (subst (lift c.1 σ) c.2) :=
      fun c hc => ih c hc (hs.lifted ok _) (simple_parts b c hc)
    have edges : ∀ c ∈ cs.map (fun x => (x.1,subst (lift x.1 σ) x.2)),
        SN (e.rules δ strings) c.2 := by
      intro c hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact sub _ hd
    cases h with
    | app =>
      unfold SimpleNode at a
      split at a <;> try contradiction
      · rename_i f x _
        rw [show node .app [(0,f),(0,x)] = app f x from rfl,sub_app]
        apply (rigid_sub a σ).apply
        · simpa [lift_zero] using sub (0,f) (by simp)
        · simpa [lift_zero] using sub (0,x) (by simp)
    | intOp op => rw [sub_node]; exact primitive_sn (.inl ⟨op,rfl⟩) edges
    | strOp op => rw [sub_node]; exact primitive_sn (.inr ⟨op,rfl⟩) edges
    | _ => rw [sub_node]; first | exact passive_sn trivial edges | cases cs <;> contradiction

end Tautic.Kernel
