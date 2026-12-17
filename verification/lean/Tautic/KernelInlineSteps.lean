import Tautic.KernelInline

namespace Tautic.Kernel.Inline
open Term

variable {G : Table} {r : Rules} {t u : Term}

theorem applications (G f xs) :
    expand G (apps f xs) = apps (expand G f) (xs.map (expand G)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (app f x)

theorem constructor (G) (h : Constructor t) : Constructor (expand G t) := by
  obtain ⟨f,n,xs,rfl⟩ := h
  rw [applications]
  exact ⟨f,n,_,rfl⟩

def branch (G : Table) (b : Branch) : Branch := (b.1,b.2.1,expand G b.2.2)
def member (G : Table) (m : Member) : Member := (m.1,expand G m.2.1,expand G m.2.2)

theorem cases_map (G f ps m s bs) :
    expand G (casesOn f ps m s bs) =
      casesOn f (ps.map (expand G)) (expand G m) (expand G s) (bs.map (branch G)) := by
  simp [casesOn,node_map,rebuild,List.map_map,Function.comp_def,edge,branch,plain]

theorem find_branch (G) (bs : List Branch) (n : String) :
    (bs.map (branch G)).find? (fun b => b.1 == n) =
      (bs.find? (fun b => b.1 == n)).map (branch G) := by
  rw [List.find?_map]
  rfl

theorem group_map (G ds i) : expand G (group ds i) = group (ds.map (member G)) i := by
  simp [group,node_map,rebuild,List.map_map,Function.comp_def,edge,member,plain,
    List.map_flatMap,List.flatMap_map]

theorem primitive_map {α : Type} {fn : α → List Input → Option Output} {op xs v}
    (h : primitive fn op xs = some v) (G) :
    primitive fn op (xs.map (expand G)) = some (expand G v) := by
  obtain ⟨closed,o,rfl⟩ := primitive_result h
  clear closed
  have same : xs.map (expand G) = xs := by
    obtain ⟨_,z,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨vs,p,res⟩ := Option.bind_eq_some_iff.mp z
    clear h z res
    induction xs generalizing vs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.mapM_cons] at p
      obtain ⟨_,hx,u⟩ := Option.bind_eq_some_iff.mp p
      obtain ⟨_,q,_⟩ := Option.bind_eq_some_iff.mp u
      rw [List.map_cons,ih _ q]
      unfold readInput at hx
      split at hx <;> first | contradiction | rfl
  rw [same]
  cases o <;> exact h

structure Simulation (G : Table) (δ ε : String → Option Term) : Prop where
  closed : Closed G
  unfold : ∀ {f b}, δ f = some b →
    (∃ a, G f = app (lam a (var 0)) (expand G b)) ∨
    (G f = const f ∧ ε f = some (expand G b))

variable {e : Registry} {δ ε : String → Option Term} {str : StrOp → List Input → Option Output}

theorem root (ok : Simulation G δ ε) (h : Root (e.rules δ str) t u) :
    Root (e.rules ε str) (expand G t) (expand G u) := by
  cases h with
  | beta a b x =>
    rw [inst_expand ok.closed]
    exact .beta (expand G a) _ _
  | zeta a x b =>
    rw [inst_expand ok.closed]
    exact .zeta (expand G a) _ _
  | @delta f b h =>
    change Root _ (G f) _
    rcases ok.unfold h with ⟨a,eq⟩ | ⟨eq,look⟩
    · rw [eq]
      exact .beta a (var 0) _
    · rw [eq]
      exact .delta look
  | @iota f ps params m name fields bs body ar found =>
    rw [cases_map,applications,List.map_append,replace_expand ok.closed]
    apply Root.iota (params := params.map (expand G)) (fields := fields.map (expand G))
    · simpa using ar
    · rw [find_branch,found,List.length_map]; rfl
  | fixR h c =>
    rw [applications,applications,inst_expand ok.closed]
    exact .fixR (by rw [List.getElem?_map,h]; rfl) (constructor G c)
  | @groupR ds i k a b xs x sel h c =>
    rw [applications,group_map,applications,replace_expand ok.closed]
    have bodies :
        ((List.range ds.length).map (group ds)).map (expand G) =
        (List.range (ds.map (member G)).length).map (group (ds.map (member G))) := by
      simp [List.map_map,Function.comp_def,group_map]
    rw [bodies]
    exact .groupR (k := k) (a := expand G a) (by rw [List.getElem?_map,sel]; rfl)
      (by rw [List.getElem?_map,h]; rfl) (constructor G c)
  | @intR op xs v h =>
    have eq : expand G (intOp op xs) = intOp op (xs.map (expand G)) := by
      simp [intOp,node_map,rebuild,List.map_map,Function.comp_def,edge,plain]
    rw [eq]
    exact .intR (primitive_map (fn := integer) h G)
  | strRefl x => exact .strRefl (expand G x)
  | @strR op xs v h =>
    have eq : expand G (strOp op xs) = strOp op (xs.map (expand G)) := by
      simp [strOp,node_map,rebuild,List.map_map,Function.comp_def,edge,plain]
    rw [eq]
    exact .strR (primitive_map (fn := str) h G)

theorem step (ok : Simulation G δ ε) (h : Step (e.rules δ str) t u) :
    Step (e.rules ε str) (expand G t) (expand G u) := by
  induction h with
  | root s => exact .root (root ok s)
  | under h l k rs _ ih =>
    rw [expand_nonempty _ _ _ (by simp),expand_nonempty _ _ _ (by simp),
      List.map_append,List.map_append,List.map_cons,List.map_cons]
    exact .under h _ k _ ih

theorem reflect (ok : Simulation G δ ε) (h : SN (e.rules ε str) (expand G t)) :
    SN (e.rules δ str) t := by
  generalize eq : expand G t = v at h
  induction h generalizing t with
  | intro v _ ih =>
    subst v
    exact .intro _ fun u p => ih _ (step ok p) rfl

end Tautic.Kernel.Inline
