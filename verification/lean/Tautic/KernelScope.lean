import Tautic.KernelCandidates

namespace Tautic.Kernel
open Term

variable {r : Rules} {d : Nat} {t u : Term}

theorem ren_scope (t : Term) {ρ : Ren} {e} (ok : ∀ i < d, ρ i < e)
    (ht : inScope d t) : inScope e (rename ρ t) := by
  induction t using structural generalizing ρ e d with
  | v i => simpa [rename,transform,inScope] using ok i (by simpa [inScope] using ht)
  | n h cs ih =>
    rw [inScope] at ht
    rw [ren_node,inScope]
    intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    apply ih y hy _ (ht y hy)
    intro i hi
    simp only at hi ⊢
    unfold up
    split
    · omega
    · have := ok (i-y.1) (by omega); omega

theorem scope_mono (h : inScope d t) {e} (p : d ≤ e) : inScope e t :=
  rename_id t ▸ ren_scope t (ρ := id) (e := e) (fun _ hi => Nat.lt_of_lt_of_le hi p) h

theorem sub_scope (t : Term) {σ : Sub} {e} (ok : ∀ i < d, inScope e (σ i))
    (ht : inScope d t) : inScope e (subst σ t) := by
  induction t using structural generalizing σ e d with
  | v i => exact ok i (by simpa [inScope] using ht)
  | n h cs ih =>
    rw [inScope] at ht
    rw [sub_node,inScope]
    intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    apply ih y hy _ (ht y hy)
    intro i hi
    simp only [lift]
    split
    · rw [inScope]; omega
    · exact ren_scope _ (fun i hi => by omega) (ok _ (by omega))

theorem scope_replace {xs : Terms} (ht : inScope (d+xs.length) t)
    (ok : ∀ x ∈ xs, inScope d x) : inScope d (subst (replace xs) t) := by
  apply sub_scope _ _ ht
  intro i hi
  unfold replace
  cases e : xs.reverse[i]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp e
    rw [List.length_reverse] at this
    simp [inScope]
    omega
  | some v => exact ok _ (List.mem_reverse.mp (List.mem_of_getElem? e))

theorem scope_inst (b : inScope (d+1) t) (x : inScope d u) : inScope d (inst t u) :=
  scope_replace (xs := [u]) b (by simpa)

theorem scope_app {f x} : inScope d (app f x) ↔ inScope d f ∧ inScope d x := by
  simp [app,inScope,plain]

theorem scope_apps {f xs} :
    inScope d (apps f xs) ↔ inScope d f ∧ ∀ x ∈ xs, inScope d x := by
  induction xs generalizing f with
  | nil => simp [apps]
  | cons x xs ih =>
    change inScope d (apps (app f x) xs) ↔ _
    rw [ih,scope_app]; simp [and_assoc]

theorem scope_group {ds i} :
    inScope d (group ds i) ↔
    ∀ y ∈ ds, inScope d y.2.1 ∧ inScope (d+ds.length) y.2.2 := by
  simp [group, inScope, plain, List.mem_flatMap]
  constructor
  · intro h k a b ha
    exact ⟨h 0 a k a b ha (.inl ⟨rfl,rfl⟩),h ds.length b k a b ha (.inr ⟨rfl,rfl⟩)⟩
  · rintro h _ _ k a b ha (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact (h k _ _ ha).1
    · exact (h k _ _ ha).2

theorem scope_cases {f ps m s bs} :
    inScope d (casesOn f ps m s bs) ↔
    (∀ x ∈ ps, inScope d x) ∧ inScope d m ∧ inScope d s ∧
    ∀ b ∈ bs, inScope (d+b.2.1) b.2.2 := by
  simp only [casesOn,inScope,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map]
  simp [and_assoc]

theorem root_scope (e : Registry) (δ : String → Option Term)
    (closed : ∀ {f t}, δ f = some t → inScope 0 t)
    (strings : StrOp → List Input → Option Output)
    (s : Root (e.rules δ strings) t u) (h : inScope d t) : inScope d u := by
  cases s with
  | beta a b x =>
    rw [scope_app] at h
    have ha := h.1
    simp [lam,inScope,plain,bindOne] at ha
    exact scope_inst ha.2 h.2
  | zeta a x b =>
    simp [letE,inScope,plain,bindOne] at h
    exact scope_inst h.2.2 h.2.1
  | delta a => exact scope_mono (closed a) (Nat.zero_le _)
  | iota _ found =>
    rw [scope_cases,scope_apps] at h
    have body := h.2.2.2 _ (List.mem_of_find?_eq_some found)
    exact scope_replace body (fun x hx => h.2.2.1.2 x (List.mem_append_right _ hx))
  | fixR _ _ =>
    rw [scope_apps] at h ⊢
    have hf := h.1
    simp [fix,inScope,plain,bindOne] at hf
    exact ⟨scope_inst hf.2 h.1,h.2⟩
  | groupR sel _ _ =>
    rw [scope_apps] at h ⊢
    have all := scope_group.mp h.1
    have body := (all _ (List.mem_of_getElem? sel)).2
    refine ⟨scope_replace ?_ ?_,h.2⟩
    · simpa using body
    · intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact scope_group.mpr all
  | intR a =>
    obtain ⟨_,o,rfl⟩ := primitive_result (fn := integer) a
    cases o <;> simp [Output.term,ctor,intLit,strLit,inScope]
  | strRefl => simp [ctor,inScope]
  | strR a =>
    obtain ⟨_,o,rfl⟩ := primitive_result (fn := strings) a
    cases o <;> simp [Output.term,ctor,intLit,strLit,inScope]

theorem step_scope (e : Registry) (δ : String → Option Term)
    (closed : ∀ {f t}, δ f = some t → inScope 0 t)
    (strings : StrOp → List Input → Option Output)
    (s : Step (e.rules δ strings) t u) (h : inScope d t) : inScope d u := by
  induction s generalizing d with
  | root a => exact root_scope e δ closed strings a h
  | under tag l k rs _ ih =>
    simp only [inScope,List.forall_mem_append,List.forall_mem_cons] at h ⊢
    exact ⟨h.1,ih h.2.1,h.2.2⟩

theorem bottom_uninhabited (e : Registry) (δ : String → Option Term)
    (closed : ∀ {f t}, δ f = some t → inScope 0 t)
    (strings : StrOp → List Input → Option Output)
    (h : inScope 0 t) : ¬ (Candidate.bottom (e.rules δ strings)).mem t :=
  Candidate.empty_closed (step_scope e δ closed strings) h

end Tautic.Kernel
