import Tautic.KernelNative

namespace Tautic.Kernel.Native
open Term

variable {r : Rules} {A B : Candidate r} {as : List (Candidate r)}
  {f t : Term} {xs ys dom : Terms} {σ : Sub} {body : Terms → Term}

theorem Args.concat (h : Args r as xs) (p : A.mem t) : Args r (as ++ [A]) (xs ++ [t]) := by
  induction h with
  | nil => exact .cons p .nil
  | cons k _ ih => exact .cons k ih

def values (σ : Sub) (n : Nat) := (List.range n).reverse.map σ

theorem values_empty (σ) : values σ 0 = [] := rfl

theorem values_push (σ n t) : values (Model.push σ t) (n+1) = values σ n ++ [t] := by
  simp only [values,List.range_succ_eq_map,List.reverse_cons,← List.map_reverse,
    List.map_append,List.map_map]
  rfl

theorem values_map (σ n) : (values var n).map (subst σ) = values σ n := by
  rw [values,values,List.map_map]; rfl

def wrap (dom : Terms) (b : Term) := dom.foldr lam b
def curried (dom : Terms) (body : Terms → Term) :=
  wrap dom (body (values var dom.length))

def Primitive (body : Terms → Term) :=
  ∀ (σ : Sub) (xs : Terms), subst σ (body xs) = body (xs.map (subst σ))

theorem sub_wrap {a b} (cl : inScope 0 a) :
    subst σ (wrap (a::dom) b) = lam a (subst (lift 1 σ) (wrap dom b)) := by
  change subst σ (lam a _) = _
  simp [wrap,lam,sub_node,plain,bindOne,lift_zero,sub_closed cl]

theorem abstract_args (ok : Stable r) {b} (forms : ∀ x ∈ dom, inScope 0 x ∧ SN r x)
    (len : dom.length = as.length)
    (k : ∀ τ, Args r as (values τ as.length) → B.mem (subst τ b)) :
    (arrows as B).mem (wrap dom b) := by
  suffices ∀ (ds : Terms) (cs ps : List (Candidate r)) (τ : Sub),
      (∀ x ∈ ds, inScope 0 x ∧ SN r x) → ds.length = cs.length →
      ps ++ cs = as → Args r ps (values τ ps.length) →
      (arrows cs B).mem (subst τ (wrap ds b)) by
    have p := this dom as [] var forms len rfl .nil
    rwa [subst_id] at p
  intro ds
  induction ds with
  | nil =>
    intro cs ps τ _ l e h
    cases cs with
    | cons => contradiction
    | nil =>
      simp only [List.append_nil] at e
      subst ps
      exact k τ h
  | cons a ds ih =>
    intro cs ps τ w l e h
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have d := w a (by simp)
      rw [sub_wrap d.1]
      intro t ht
      apply Candidate.beta _ ok d.2 (c.sn ht)
      rw [Model.inst_lift]
      apply ih cs (ps ++ [c]) _ (fun x hx => w x (by simp [hx])) (by simpa using l)
      · simpa using e
      · simp only [List.length_append,List.length_singleton,values_push]
        exact h.concat ht

theorem curried_mem (ok : Stable r) (forms : ∀ x ∈ dom, inScope 0 x ∧ SN r x)
    (len : dom.length = as.length) (sub : Primitive body) (run : ∀ xs, Args r as xs → B.mem (body xs)) :
    (arrows as B).mem (curried dom body) := by
  apply abstract_args ok forms len
  intro τ h
  rw [sub,values_map,len]
  exact run _ h

theorem curried_steps (r) (forms : ∀ x ∈ dom, inScope 0 x) (len : dom.length = xs.length)
    (sub : Primitive body) :
    Steps r (apps (curried dom body) xs) (body xs) := by
  suffices ∀ (ds xs : Terms) (σ : Sub) (m : Nat), (∀ x ∈ ds, inScope 0 x) →
      ds.length = xs.length →
      Steps r (apps (subst σ (wrap ds (body (values var (m+ds.length))))) xs)
        (body (values σ m ++ xs)) by
    have p := this dom xs var 0 forms len
    simpa only [subst_id,Nat.zero_add,values_empty,List.nil_append] using p
  intro ds
  induction ds with
  | nil =>
    intro xs σ m _ l
    cases xs with
    | cons => contradiction
    | nil =>
      simp only [wrap,List.foldr_nil,List.length_nil,Nat.add_zero,List.append_nil]
      rw [sub,values_map]
      exact .refl
  | cons a ds ih =>
    intro xs σ m w l
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [sub_wrap (w a (by simp))]
      have k := ih xs (Model.push σ x) (m+1) (fun y z => w _ (by simp [z])) (by simpa using l)
      rw [values_push,List.append_assoc,List.singleton_append,
        show m+1+ds.length = m + (a::ds).length by simp; omega] at k
      clear ih
      generalize e : body (values var (m + (a::ds).length)) = b at k ⊢
      have s := Step.apps (r := r) (.root (.beta a (subst (lift 1 σ) (wrap ds b)) x)) xs
      rw [Model.inst_lift] at s
      exact Steps.trans (.tail .refl s) k

theorem wrap_closed {d : Nat} (w : ∀ x ∈ dom, inScope 0 x) (h : inScope (d + dom.length) t) :
    inScope d (wrap dom t) := by
  induction dom generalizing d with
  | nil => simpa [wrap] using h
  | cons a ds ih =>
    have m := ih (d := d+1) (fun y p => w y (by simp [p]))
      (by rw [show d+1+ds.length = d + (a::ds).length by simp; omega]; exact h)
    change inScope d (lam a (wrap ds t))
    simp [lam,plain,bindOne,inScope,scope_mono (w a (by simp)) (Nat.zero_le d),m]

def applyNode (h : Head) (xs : Terms) := node h (xs.map plain)

theorem node_sub (h) : Primitive (applyNode h) := by
  intro σ xs
  simp [applyNode,sub_node,List.map_map,Function.comp_def,plain,lift_zero]

theorem node_closed (h) (w : ∀ x ∈ dom, inScope 0 x) : inScope 0 (curried dom (applyNode h)) := by
  apply wrap_closed w
  simp [applyNode,values,inScope,plain]

theorem builtin_mem {e : Registry} {δ strings} {h : Head}
    (ok : Stable (e.rules δ strings)) {cs : List (Candidate (e.rules δ strings))}
    (w : ∀ x ∈ dom, inScope 0 x ∧ SN (e.rules δ strings) x) (l : dom.length = cs.length)
    (tag : (∃ op, h = .intOp op) ∨ (∃ op, h = .strOp op)) :
    (arrows cs (Candidate.top (e.rules δ strings))).mem (curried dom (applyNode h)) := by
  apply curried_mem ok w l (node_sub h)
  intro xs p
  apply primitive_sn tag
  intro z hz
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp hz
  exact p.sn _ k

end Tautic.Kernel.Native
