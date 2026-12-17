import Tautic.KernelInduction

namespace Tautic.Kernel
open Term

theorem snoc {α : Type} {P : List α → Prop} (nil : P [])
    (last : ∀ l x, P l → P (l ++ [x])) (xs : List α) : P xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons x xs ih => rw [List.reverse_cons]; exact last _ _ ih

theorem apps_snoc (f : Term) (xs : Terms) (x) :
    apps f (xs ++ [x]) = app (apps f xs) x := by simp [apps,List.foldl_append]

variable {r : Rules} {d : DataSpec} {f n : String} {xs ys : Terms} {t u : Term}

theorem RecursiveHead.not_data (h : RecursiveHead t) : ¬ dataHead t := by
  induction h with
  | fix => simp [Kernel.fix,dataHead]
  | group => simp [Kernel.group,dataHead]
  | more _ ih => simpa [app,plain,dataHead] using ih

theorem data_app_inv {a x} (c : dataHead a) (s : Step r (app a x) u) :
    (∃ b, Step r a b ∧ u = app b x) ∨ (∃ y, Step r x y ∧ u = app a y) := by
  rcases s.appInv with recH | ⟨_,_,rfl,_⟩ | p
  · exact False.elim (recH.1.not_data c)
  · simp [lam,dataHead] at c
  · exact p

theorem ctor_no_step : ¬ Step r (ctor f n) u := by
  intro s
  rcases s.nodeInv with h | ⟨_,_,h⟩
  · exact h.active trivial
  · cases h

theorem ctor_step (s : Step r (apps (ctor f n) xs) t) :
    ∃ ys, t = apps (ctor f n) ys ∧ EdgeRed r (xs.map plain) (ys.map plain) := by
  suffices ∃ l x y rs, xs = l ++ x::rs ∧ t = apps (ctor f n) (l ++ y::rs) ∧ Step r x y by
    obtain ⟨l,x,y,rs,rfl,rfl,h⟩ := this
    exact ⟨_,rfl,by simp only [List.map_append,List.map_cons]; exact .atPos _ _ _ h⟩
  induction xs using snoc generalizing t with
  | nil => exact False.elim (ctor_no_step s)
  | last xs x ih =>
    rw [apps_snoc] at s
    have c : Constructor (apps (ctor f n) xs) := ⟨_,_,_,rfl⟩
    rcases data_app_inv c.data s with ⟨b,p,rfl⟩ | ⟨y,p,rfl⟩
    · obtain ⟨l,y,z,rs,rfl,rfl,h⟩ := ih p
      refine ⟨l,y,z,rs ++ [x],by simp,?_,h⟩
      rw [← apps_snoc]; simp
    · exact ⟨xs,x,y,[],rfl,(apps_snoc _ _ _).symm,p⟩

theorem ctor_reduct (s : Steps r (apps (ctor f n) xs) u) :
    ∃ ys, u = apps (ctor f n) ys ∧ Parallel r (xs.map plain) (ys.map plain) := by
  induction s with
  | refl => exact ⟨_,rfl,.refl _⟩
  | tail _ h ih =>
    obtain ⟨ys,rfl,p⟩ := ih
    obtain ⟨zs,rfl,q⟩ := ctor_step h
    exact ⟨_,rfl,p.step q⟩

theorem ctor_sn (h : ∀ x ∈ xs, SN r x) : SN r (apps (ctor f n) xs) := by
  have a : EdgesSN r (xs.map plain) := edges_sn (by simpa [List.forall_mem_map])
  generalize e : xs.map plain = es at a
  clear h
  induction a generalizing xs with
  | intro es _ ih =>
    subst es
    constructor
    intro t red
    obtain ⟨ys,rfl,p⟩ := ctor_step red
    exact ih _ p rfl

theorem Data.construct (args : ∀ x ∈ xs, SN r x)
    (ok : ∀ ys, Parallel r (xs.map plain) (ys.map plain) →
      d.valid (apps (ctor f n) ys) ∧ ∀ x, d.child (apps (ctor f n) ys) x → Data r d x) :
    Data r d (apps (ctor f n) xs) := by
  refine ⟨ctor_sn args,?_,?_,?_⟩
  · intro u s _
    obtain ⟨ys,rfl,_⟩ := ctor_reduct s
    exact .inr ⟨_,_,_,rfl⟩
  · intro u s _
    obtain ⟨ys,rfl,p⟩ := ctor_reduct s
    exact (ok ys p).1
  · rintro x ⟨u,s,_,c⟩
    obtain ⟨ys,rfl,p⟩ := ctor_reduct s
    exact (ok ys p).2 x c

end Tautic.Kernel
