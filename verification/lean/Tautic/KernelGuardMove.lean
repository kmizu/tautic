import Tautic.KernelContract

namespace Tautic.Kernel.Reduce
open Term
variable {r : Rules} {t u v : Term} {xs : Terms} {es ds : Edges}


theorem peel (f : Term) (xs ys : Terms) :
    spine (apps f xs) ys = spine f (xs ++ ys) := by
  induction xs using snoc generalizing ys with
  | nil => rfl
  | last us x ih => rw [apps_snoc,app,spine,ih,List.append_assoc]; rfl

theorem is_ctor (h : Constructor t) : isCtor t := by
  obtain ⟨_,_,_,rfl⟩ := h
  rw [isCtor,peel]; rfl

theorem transport_ok (p : Move r t) : (transport t p).isSome := by
  simp [transport]

theorem app_guard (h : (guarded r (app t u)).isSome) :
    (contract r (app t u)).isSome := by
  generalize e : app t u = v at *
  unfold contract
  split <;> first | exact h | rfl | cases e

theorem guard_ok {f : Term} (h : (atGuard r f xs).isSome)
    (g : spine f xs = (f,xs)) (ne : xs ≠ []) :
    (contract r (apps f xs)).isSome := by
  suffices (guarded r (apps f xs)).isSome by
    cases xs using snoc with
    | nil => contradiction
    | last => rw [apps_snoc] at this ⊢; exact app_guard this
  unfold guarded
  rw [peel,List.append_nil,g]
  obtain ⟨p,e⟩ := Option.isSome_iff_exists.mp h
  simp only [e,Option.bind_eq_bind,Option.bind_some]
  exact transport_ok _

theorem unpack_eq (ms : List Member) (n) :
    unpack (ms.map Prod.fst) (memberEdges n ms) = some ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨k,a,b⟩ := m
    change unpack (k::_) ((0,a)::(n,b)::memberEdges n ms) = _
    simp [unpack,ih]

theorem fix_ok {x k a b} (h : xs[k]? = some x) (e : Constructor x) :
    (contract r (apps (fix k a b) xs)).isSome := by
  apply guard_ok _ rfl (by rintro rfl; simp at h)
  unfold fix
  rw [atGuard]
  split <;> simp_all [is_ctor e]

theorem group_ok {ms : List Member} {i k a b x}
    (g : ms[i]? = some (k,a,b)) (h : xs[k]? = some x) (e : Constructor x) :
    (contract r (apps (group ms i) xs)).isSome := by
  apply guard_ok _ rfl (by rintro rfl; simp at h)
  change (atGuard r (node (.group (ms.map Prod.fst) i) (memberEdges ms.length ms)) xs).isSome
  rw [atGuard,unpack_eq]
  simp only [Option.bind_eq_bind,Option.bind_some]
  split
  · rename_i bad; rw [g] at bad; cases bad
  · rename_i y; rw [g] at y; cases y
    split
    · rename_i bad; rw [h] at bad; cases bad
    · rename_i z; rw [h] at z; cases z
      rw [dif_pos (is_ctor e)]
      exact transport_ok _

end Tautic.Kernel.Reduce
