import Tautic.KernelScope

namespace Tautic.Kernel.Inline
open Term

abbrev Table := String → Term
def Closed (G : Table) := ∀ f, inScope 0 (G f)

variable {G : Table} {r : Rules} {t u : Term}

-- Replace a named reference by a closed expansion. A stored expansion
-- includes the cost of unfolding the reference, even for an identity.
def rebuild (G : Table) (h : Head) (cs : Edges) : Term :=
  match h,cs with
  | .const f, [] => G f
  | _, _ => node h cs

mutual
  def expand (G : Table) : Term → Term
    | var i => var i
    | node h cs => rebuild G h (edges G cs)
  def edges (G : Table) : Edges → Edges
    | [] => []
    | (k,t)::cs => (k,expand G t)::edges G cs
end

def edge (G : Table) (e : Nat × Term) := (e.1,expand G e.2)

theorem edges_map (G cs) : edges G cs = cs.map (edge G) := by
  induction cs with
  | nil => rfl
  | cons a cs ih => cases a; rw [edges,ih]; rfl

theorem node_map (G h cs) :
    expand G (node h cs) = rebuild G h (cs.map (edge G)) := by
  rw [expand,edges_map]

theorem expand_nonempty (G h cs) (p : cs ≠ []) :
    expand G (node h cs) = node h (cs.map (edge G)) := by
  rw [node_map]
  cases cs with
  | nil => contradiction
  | cons => cases h <;> rfl

theorem rename_expand (cl : Closed G) (t : Term) (ρ : Ren) :
    expand G (rename ρ t) = rename ρ (expand G t) := by
  induction t using structural generalizing ρ with
  | v => rfl
  | n h cs ih =>
    cases cs with
    | nil =>
      cases h with
      | const f =>
        change G f = rename ρ (G f)
        rw [rename_as_sub,sub_closed (cl f)]
      | _ => rfl
    | cons c cs =>
      rw [ren_node,expand_nonempty _ _ _ (by simp),expand_nonempty _ _ _ (by simp),
        ren_node,List.map_map,List.map_map]
      congr 1
      apply List.map_congr_left
      intro e he
      simp only [edge,Function.comp_apply,ih e he]

theorem lift_map (cl : Closed G) (σ : Sub) (k) :
    expand G ∘ lift k σ = lift k (expand G ∘ σ) := by
  funext i
  simp only [lift,Function.comp_apply]
  split
  · rfl
  · exact rename_expand cl _ _

theorem subst_expand (cl : Closed G) (t : Term) (σ : Sub) :
    expand G (subst σ t) = subst (expand G ∘ σ) (expand G t) := by
  induction t using structural generalizing σ with
  | v => rfl
  | n h cs ih =>
    cases cs with
    | nil =>
      cases h with
      | const f =>
        change G f = subst (expand G ∘ σ) (G f)
        rw [sub_closed (cl f)]
      | _ => rfl
    | cons c cs =>
      rw [sub_node,expand_nonempty _ _ _ (by simp),expand_nonempty _ _ _ (by simp),
        sub_node,List.map_map,List.map_map]
      congr 1
      apply List.map_congr_left
      intro e he
      simp only [edge,Function.comp_apply,ih e he,lift_map cl]

theorem replace_expand (cl : Closed G) (xs b) :
    expand G (subst (replace xs) b) = subst (replace (xs.map (expand G))) (expand G b) := by
  rw [subst_expand cl]
  congr 1
  funext i
  simp only [Function.comp_apply,replace,List.length_map,← List.map_reverse,List.getElem?_map]
  cases xs.reverse[i]? <;> rfl

theorem inst_expand (cl : Closed G) (b x) :
    expand G (inst b x) = inst (expand G b) (expand G x) :=
  replace_expand cl [x] b

theorem scope (cl : Closed G) {d} (h : inScope d t) : inScope d (expand G t) := by
  induction t using structural generalizing d with
  | v => exact h
  | n tag cs ih =>
    cases cs with
    | nil =>
      cases tag with
      | const f => exact scope_mono (cl f) (Nat.zero_le _)
      | _ => exact h
    | cons =>
      rw [expand_nonempty _ _ _ (by simp),inScope]
      rw [inScope] at h
      intro c hc
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
      exact ih _ he (h _ he)

end Tautic.Kernel.Inline
