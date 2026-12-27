import Tautic.OwnedCheck
/-! Accepted code runs in a heap without memory errors, and it frees everything that it does not return. -/
namespace Tautic.Owned
open Res Tree

/-- The values `vs` in `H` are the tree, and `A` lists the addresses of its blocks. -/
def Holds (H : Cells) : Tree → List Val → List Nat → Prop
  | .word n, vs, A => vs = [.word n] ∧ A = []
  | .gone, vs, A => vs = [.gone] ∧ A = []
  | .node c fs, vs, A => ∃ a ws B, vs = [.ptr a] ∧ A = a :: B ∧ H a = some (c, ws) ∧ fs.isList ∧ Holds H fs ws B
  | .nil, vs, A => vs = [] ∧ A = []
  | .cons h t, vs, A => ∃ v ws B C, vs = v :: ws ∧ A = B ++ C ∧ h.isVal ∧ t.isList ∧ Holds H h [v] B ∧ Holds H t ws C

theorem Holds.congr {H H' : Cells} : ∀ {t : Tree} {vs A}, Holds H t vs A → (∀ a ∈ A, H' a = H a) → Holds H' t vs A
  | .word _, _, _, h, _ | .gone, _, _, h, _ | .nil, _, _, h, _ => h
  | .node _ _, _, _, ⟨a, ws, B, e1, e2, e3, l, h⟩, g =>
    ⟨a, ws, B, e1, e2, by rw [g a (by simp [e2]), e3], l, h.congr fun b hb => g b (by simp [e2, hb])⟩
  | .cons _ _, _, _, ⟨v, ws, B, C, e1, e2, i, l, h1, h2⟩, g =>
    ⟨v, ws, B, C, e1, e2, i, l, h1.congr fun b hb => g b (by simp [e2, hb]), h2.congr fun b hb => g b (by simp [e2, hb])⟩

theorem Holds.used {H : Cells} : ∀ {t : Tree} {vs A}, Holds H t vs A → ∀ a ∈ A, H a ≠ none
  | .word _, _, _, h, _, k | .gone, _, _, h, _, k | .nil, _, _, h, _, k => by simp [h.2] at k
  | .node _ _, _, _, ⟨a, ws, B, _, e2, e3, _, h⟩, b, k => by
    subst e2
    rcases List.mem_cons.1 k with rfl | k
    · simp [e3]
    · exact h.used b k
  | .cons _ _, _, _, ⟨v, ws, B, C, _, e2, _, _, h1, h2⟩, b, k => by
    subst e2
    rcases List.mem_append.1 k with k | k
    · exact h1.used b k
    · exact h2.used b k

theorem Holds.length {H : Cells} : ∀ {t : Tree} {vs A}, t.isList → Holds H t vs A → vs.length = t.size
  | .nil, _, _, _, h => by simp [h.1, size]
  | .cons _ _, _, _, _, ⟨_, _, _, _, e, _, _, l, _, h⟩ => by simp [e, size, h.length l]

/-- The heap does what the trees do. Its fuel can end earlier. A fault of the trees allows anything. -/
def Sim {α β : Type} (r : Res α) (q : Res β) (R : α → β → Prop) : Prop :=
  match q, r with
  | fault, _ => True
  | ok b, ok a => R a b
  | ok _, out | wrong, wrong | wrong, out | out, out | lost, lost | lost, out => True
  | _, _ => False
@[simp] theorem sim_fault {α β : Type} (r : Res α) (R : α → β → Prop) : Sim r fault R = True := by cases r <;> rfl
@[simp] theorem sim_ok {α β : Type} (a : α) (b : β) (R : α → β → Prop) : Sim (ok a) (ok b) R = R a b := rfl
@[simp] theorem sim_wrong {α β : Type} (R : α → β → Prop) : Sim wrong wrong R = True := rfl
@[simp] theorem sim_out {α β : Type} (b : β) (R : α → β → Prop) : Sim out (ok b) R = True := rfl
theorem Sim.bind {α β γ δ : Type} {r : Res α} {q : Res β} {f : α → Res γ} {g : β → Res δ} {Q : α → β → Prop} {R : γ → δ → Prop}
    (h : Sim r q Q) (k : ∀ a b, r = ok a → q = ok b → Q a b → Sim (f a) (g b) R) : Sim (r >>= f) (q >>= g) R := by
  cases r <;> cases q <;> simp_all [Sim] <;> cases g _ <;> trivial
theorem Sim.imp {α β : Type} {r : Res α} {q : Res β} {Q R : α → β → Prop} (h : Sim r q Q)
    (k : ∀ a b, r = ok a → q = ok b → Q a b → R a b) : Sim r q R := by
  cases r <;> cases q <;> simp_all [Sim]

/-- Reads field `k`, and tells how the rest stays as it is when the field changes. -/
theorem idx_sim {H : Cells} : ∀ {t : Tree} {vs A} (k : Nat), t.isList → Holds H t vs A →
    Sim (idx vs k) (t.idx k) fun v u => u.isVal ∧ ∃ B C D, A = B ++ C ++ D ∧ Holds H u [v] C ∧
      ∀ H' u' w C', u'.isVal → Holds H' u' [w] C' → (∀ a, a ∈ B ∨ a ∈ D → H' a = H a) → Holds H' (t.set k u') (vs.set k w) (B ++ C' ++ D)
  | .nil, _, _, k, _, h => by simp [h.1, idx, Tree.idx]
  | .cons h t, _, _, 0, _, ⟨v, ws, B, C, rfl, rfl, i, l, h1, h2⟩ => by
    simp only [idx, List.getElem?_cons_zero, Tree.idx, sim_ok]
    exact ⟨i, [], B, C, by simp, h1, fun H' u' w C' i' h' g =>
      ⟨w, ws, C', C, by simp, by simp, i', l, h', h2.congr fun a ha => g a (.inr ha)⟩⟩
  | .cons h t, _, _, k + 1, _, ⟨v, ws, B, C, rfl, rfl, i, l, h1, h2⟩ => by
    have := idx_sim k l h2
    simp only [idx, List.getElem?_cons_succ, Tree.idx] at this ⊢
    refine this.imp fun x u _ _ ⟨iu, B', C', D', e, hu, g⟩ => ⟨iu, B ++ B', C', D', by simp [e], hu, fun H' u' w C'' i' h' k' => ?_⟩
    refine ⟨v, ws.set k w, B, B' ++ C'' ++ D', by simp, by simp, i, list_set _ _ l, h1.congr fun a ha => k' a (.inl (by simp [ha])), ?_⟩
    exact g H' u' w C'' i' h' fun a ha => k' a (ha.imp (fun z => by simp [z]) id)

theorem walk_sim {H : Cells} : ∀ {p : List Nat} {t : Tree} {v A}, t.isVal → Holds H t [v] A →
    Sim (walk H v p) (t.walk p) fun w u => u.isVal ∧ ∃ B, Holds H u [w] B ∧ ∀ a ∈ B, a ∈ A
  | [], t, v, A, i, h => by simp only [walk_nil]; cases v <;> exact ⟨i, A, h, fun _ => id⟩
  | k :: p, .node c fs, v, A, _, ⟨a, ws, B, e1, e2, e3, l, h⟩ => by
    simp at e1; subst e1 e2
    simp only [walk, load, e3, ok_bind, Tree.walk]
    refine (idx_sim k l h).bind fun w u _ _ ⟨iu, B', C, D, e, hu, _⟩ => ?_
    exact (walk_sim iu hu).imp fun _ _ _ _ ⟨x, E, y, z⟩ => ⟨x, E, y, fun b hb => by simp [e, z b hb]⟩
  | _ :: _, .word _, v, _, _, h => by simp [Holds] at h; simp [h.1, walk, Tree.walk]
  | _ :: _, .gone, v, _, _, h => by simp [Tree.walk]

theorem cut_sim : ∀ {p : List Nat} {H : Cells} {t : Tree} {v A}, t.isVal → Holds H t [v] A → A.Nodup →
    Sim (cut H v p) (t.cut p) fun r q => q.1.isVal ∧ q.2.isVal ∧ (∃ B C, Holds r.2.2 q.1 [r.1] B ∧ Holds r.2.2 q.2 [r.2.1] C ∧ A.Perm (B ++ C)) ∧
      (∀ a, a ∉ A → r.2.2 a = H a) ∧ ∀ a, r.2.2 a = none ↔ H a = none
  | [], H, t, v, A, i, h, _ => by
    cases t with
    | gone => simp [Tree.cut]
    | word n =>
      obtain ⟨e, rfl⟩ := h; simp at e; subst e
      exact ⟨rfl, rfl, ⟨[], [], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp⟩, fun _ _ => rfl, fun _ => Iff.rfl⟩
    | node c fs =>
      have h' := h
      obtain ⟨a, ws, B, e1, _⟩ := h; simp at e1; subst e1
      exact ⟨rfl, rfl, ⟨A, [], h', ⟨rfl, rfl⟩, by simp⟩, fun _ _ => rfl, fun _ => Iff.rfl⟩
    | nil | cons _ _ => simp [isVal] at i
  | k :: p, H, .node c fs, v, A, _, ⟨a, ws, B, e1, e2, e3, l, h⟩, nd => by
    simp at e1; subst e1 e2
    simp only [cut, load, e3, ok_bind, Tree.cut]
    refine (idx_sim k l h).bind fun w u _ _ ⟨iu, B', C, D, e, hu, put⟩ => ?_
    subst e
    have nd' := nd
    simp only [List.nodup_cons, List.nodup_append, List.mem_append, not_or] at nd'
    obtain ⟨⟨⟨na1, na2⟩, na3⟩, ⟨⟨_, ndC, d1⟩, _, d2⟩⟩ := nd'
    refine (cut_sim iu hu ndC).bind fun ⟨x, y, H'⟩ ⟨x', y'⟩ _ _ ⟨i1, i2, ⟨E, F, h1, h2, pm⟩, out', dom⟩ => ?_
    dsimp only at *
    have mem : ∀ z, z ∈ E ∨ z ∈ F → z ∈ C := fun z hz => pm.mem_iff.2 (List.mem_append.2 hz)
    have ne : ∀ z, z ≠ a → (H'.put a (some (c, ws.set k y))) z = H' z := fun z hz => by simp [Cells.put, hz]
    refine ⟨i1, rfl, ⟨E, a :: (B' ++ F ++ D), h1.congr fun z hz => ne z fun e => na2 (e ▸ mem z (.inl hz)), ?_, ?_⟩, fun z hz => ?_, fun z => ?_⟩
    · refine ⟨a, ws.set k y, B' ++ F ++ D, rfl, rfl, by simp [Cells.put], list_set _ _ l, ?_⟩
      refine put _ _ _ _ i2 (h2.congr fun z hz => ne z fun e => na2 (e ▸ mem z (.inr hz))) fun z hz => ?_
      have hza : z ≠ a := fun e => by subst e; exact hz.elim na1 na3
      dsimp only; rw [ne z hza]
      exact out' z fun hc => hz.elim (fun hb => d1 z hb z hc rfl) fun hd => d2 z (.inr hc) z hd rfl
    · rw [List.perm_iff_count] at pm ⊢
      intro z
      have := pm z
      simp only [List.count_append, List.count_cons] at this ⊢
      omega
    · simp only [List.mem_cons, List.mem_append, not_or] at hz
      dsimp only; rw [ne z hz.1]; exact out' z hz.2.1.2
    · by_cases hz : z = a
      · subst hz; simp [Cells.put, e3]
      · dsimp only; rw [ne z hz]; exact dom z
  | _ :: _, _, .word _, v, _, _, h, _ => by simp [Holds] at h; simp [h.1, cut, Tree.cut]
  | _ :: _, _, .gone, v, _, _, h, _ => by simp [Tree.cut]

theorem drop_spec : ∀ (n : Nat) {H : Cells} {t : Tree} {vs A}, t.isList → Holds H t vs A → A.Nodup →
    drop n H vs = out ∨ ∃ H', drop n H vs = ok H' ∧ (∀ a, a ∉ A → H' a = H a) ∧ ∀ a ∈ A, H' a = none
  | 0, _, _, _, _, _, _, _ => .inl rfl
  | n + 1, H, .nil, _, _, _, ⟨rfl, rfl⟩, _ => .inr ⟨H, rfl, fun _ _ => rfl, by simp⟩
  | n + 1, H, .cons h t, _, _, _, ⟨v, ws, B, C, rfl, rfl, i, l, h1, h2⟩, nd => by
    have nd' := List.nodup_append.1 nd
    cases h with
    | nil | cons _ _ => simp [isVal] at i
    | word k | gone =>
      obtain ⟨e, rfl⟩ := h1; simp at e; subst e
      simpa [drop] using drop_spec n l h2 (by simpa using nd)
    | node c fs =>
      obtain ⟨a, us, D, e1, rfl, e3, l', h1⟩ := h1
      simp at e1; subst e1
      simp only [drop, load, e3, ok_bind]
      have nda := List.nodup_cons.1 nd'.1
      have p1 : ∀ z, z ≠ a → (H.put a none) z = H z := fun z hz => by simp [Cells.put, hz]
      rcases drop_spec n l' (h1.congr fun z hz => p1 z fun e => nda.1 (e ▸ hz)) nda.2 with e | ⟨H1, e, o1, d1⟩
      · exact .inl (by simp [e])
      simp only [e, ok_bind]
      have sep : ∀ z ∈ C, z ≠ a ∧ z ∉ D := fun z hz =>
        ⟨fun e => nd'.2.2 a (by simp) z hz e.symm, fun hd => nd'.2.2 z (by simp [hd]) z hz rfl⟩
      rcases drop_spec n l (h2.congr fun z hz => (o1 z (sep z hz).2).trans (p1 z (sep z hz).1)) nd'.2.1 with e | ⟨H2, e, o2, d2⟩
      · exact .inl e
      refine .inr ⟨H2, e, fun z hz => ?_, fun z hz => ?_⟩
      · simp only [List.mem_append, List.mem_cons, not_or] at hz
        rw [o2 z hz.2, o1 z hz.1.2, p1 z hz.1.1]
      · by_cases hc : z ∈ C
        · exact d2 z hc
        rw [o2 z hc]
        simp only [List.mem_append, List.mem_cons, hc, or_false] at hz
        by_cases hd : z ∈ D
        · exact d1 z hd
        · obtain rfl := hz.resolve_right hd
          rw [o1 z hd]; simp [Cells.put]

theorem dup_spec : ∀ (n : Nat) {H : Cells} {i : Nat} {t : Tree} {vs A}, t.isList → t.whole → Holds H t vs A → (∀ a, i ≤ a → H a = none) →
    dup n H i vs = out ∨ ∃ ws H' j B, dup n H i vs = ok (ws, H', j) ∧ Holds H' t ws B ∧ B.Nodup ∧ i ≤ j ∧ (∀ a, a < i → H' a = H a) ∧
      (∀ a, j ≤ a → H' a = none) ∧ ∀ a, a ∈ B ↔ i ≤ a ∧ a < j
  | 0, _, _, _, _, _, _, _, _, _ => .inl rfl
  | n + 1, H, i, .nil, _, _, _, _, ⟨rfl, rfl⟩, f => .inr ⟨[], H, i, [], rfl, ⟨rfl, rfl⟩, by simp, Nat.le_refl _, fun _ _ => rfl, f, fun a => by simp⟩
  | n + 1, H, i, .cons h t, _, _, _, w, ⟨v, ws, B, C, rfl, rfl, iv, l, h1, h2⟩, f => by
    simp only [whole, Bool.and_eq_true] at w
    cases h with
    | nil | cons _ _ => simp [isVal] at iv
    | gone => simp [whole] at w
    | word k =>
      obtain ⟨e, rfl⟩ := h1; simp at e; subst e
      simp only [dup]
      rcases dup_spec n l w.2 h2 f with e | ⟨us, H', j, D, e, a, b⟩
      · exact .inl (by simp [e])
      · exact .inr ⟨.word k :: us, H', j, D, by simp [e], ⟨.word k, us, [], D, rfl, rfl, rfl, l, ⟨rfl, rfl⟩, a⟩, b⟩
    | node c fs =>
      obtain ⟨a, us, D, e1, rfl, e3, l', h1⟩ := h1
      simp at e1; subst e1
      simp only [dup, load, e3, ok_bind]
      rcases dup_spec n l' (by simpa [whole] using w.1) h1 f with e | ⟨us', H1, j, E, e, k1, k2, k3, k4, k5, k6⟩
      · exact .inl (by simp [e])
      simp only [e, ok_bind]
      have old : ∀ a ∈ C, a < i := fun a ha => Nat.lt_of_not_le fun k => h2.used a ha (f a k)
      have pne : ∀ z, z ≠ j → (H1.put j (some (c, us'))) z = H1 z := fun z hz => by simp [Cells.put, hz]
      rcases dup_spec n (H := H1.put j (some (c, us'))) (i := j + 1) l w.2
          (h2.congr fun a ha => by have := old a ha; rw [pne a (by omega), k4 a this])
          (fun a ha => by rw [pne a (by omega)]; exact k5 a (by omega)) with e' | ⟨vs', H2, j', F, e', m1, m2, m3, m4, m5, m6⟩
      · exact .inl (by simp [e'])
      refine .inr ⟨.ptr j :: vs', H2, j', (j :: E) ++ F, by simp [e'], ?_, ?_, by omega, fun a ha => ?_, m5, fun a => ?_⟩
      · refine ⟨.ptr j, vs', j :: E, F, rfl, rfl, rfl, l, ⟨j, us', E, rfl, rfl, by rw [m4 j (by omega)]; simp [Cells.put], l', ?_⟩, m1⟩
        exact k1.congr fun a ha => by have := (k6 a).1 ha; rw [m4 a (by omega), pne a (by omega)]
      · refine List.nodup_append.2 ⟨List.nodup_cons.2 ⟨fun k => by have := (k6 j).1 k; omega, k2⟩, m2, fun a ha b hb e => ?_⟩
        subst e
        have := (m6 a).1 hb
        rcases List.mem_cons.1 ha with rfl | ha
        · omega
        · have := (k6 a).1 ha; omega
      · rw [m4 a (by omega), pne a (by omega), k4 a ha]
      · simp only [List.cons_append, List.mem_cons, List.mem_append, k6, m6]; omega

/-- `L` lists the blocks in use. -/
def Exact (H : Cells) (L : List Nat) : Prop := L.Nodup ∧ ∀ a, H a ≠ none ↔ a ∈ L

theorem Exact.perm {H L L'} (h : Exact H L) (p : L.Perm L') : Exact H L' :=
  ⟨p.nodup_iff.1 h.1, fun a => (h.2 a).trans p.mem_iff⟩

/-- The heap has the stack `ts`, and the code holds `us` outside of it. Each block belongs to one of these. -/
def Live (s : Heap) (us : Tree) (vs : List Val) (ts : Tree) : Prop :=
  us.isList ∧ ts.isList ∧ (∀ a, s.next ≤ a → s.cells a = none) ∧
    ∃ A B, Holds s.cells us vs A ∧ Holds s.cells ts s.stack B ∧ Exact s.cells (A ++ B)

theorem Live.length {s us vs ts} (h : Live s us vs ts) : s.stack.length = ts.size :=
  let ⟨_, l, _, _, _, _, b, _⟩ := h; b.length l

theorem holds_add {H : Cells} {u : Tree} {v C} (i : u.isVal) (hu : Holds H u [v] C) :
    ∀ {t : Tree} {vs B}, t.isList → Holds H t vs B → Holds H (t.add u) (vs ++ [v]) (B ++ C)
  | .nil, _, _, _, ⟨rfl, rfl⟩ => ⟨v, [], C, [], by simp, by simp, i, rfl, hu, rfl, rfl⟩
  | .cons _ _, _, _, _, ⟨w, ws, D, E, rfl, rfl, j, l, h1, h2⟩ =>
    ⟨w, ws ++ [v], D, E ++ C, by simp, by simp, j, list_add _ l, h1, holds_add i hu l h2⟩

theorem Live.push {s us u vs v ts} (h : Live s (cons u us) (v :: vs) ts) : Live (heap.push s v) us vs (ts.add u) := by
  obtain ⟨l1, l2, f, A, B, ⟨v', ws, C, D, e, rfl, i, l, h1, h2⟩, b, x⟩ := h
  simp at e; obtain ⟨rfl, rfl⟩ := e
  refine ⟨l, list_add _ l2, f, D, B ++ C, h2, holds_add i h1 l2 b, x.perm ?_⟩
  rw [List.perm_iff_count]; intro z; simp only [List.count_append]; omega

theorem holds_init {H : Cells} : ∀ {t : Tree} {vs B}, t.isList → t ≠ nil → Holds H t vs B →
    ∃ ws v u C D, vs = ws ++ [v] ∧ B = C ++ D ∧ u.isVal ∧ Holds H t.init ws C ∧ Holds H u [v] D
  | .nil, _, _, _, h, _ => absurd rfl h
  | .cons u .nil, _, _, _, _, ⟨v, _, C, _, rfl, rfl, i, _, h1, rfl, rfl⟩ => ⟨[], v, u, [], C, by simp, by simp, i, ⟨rfl, rfl⟩, h1⟩
  | .cons u (.cons u' t), _, _, _, _, ⟨v, ws, C, D, rfl, rfl, i, l, h1, h2⟩ => by
    obtain ⟨ws', w, x, E, F, rfl, rfl, i', a, b⟩ := holds_init l (by simp) h2
    exact ⟨v :: ws', w, x, C ++ E, F, by simp, by simp, i', ⟨v, ws', C, E, rfl, rfl, i, list_init l, h1, a⟩, b⟩

theorem pop_sim {s us vs ts} (n : Nat) (h : Live s us vs ts) :
    Sim (heap.pop n s) (trees.pop n ts) fun s' ts' => Live s' us vs ts' := by
  obtain ⟨l1, l2, f, A, B, a, b, x⟩ := h
  by_cases e : ts = nil
  · subst e
    simp [heap, trees, b.1]
  obtain ⟨ws, v, u, C, D, e1, rfl, i, h1, h2⟩ := holds_init l2 e b
  have et : trees.pop n ts = ok ts.init := by cases ts <;> simp_all [trees, isList]
  rw [et]
  simp only [heap, e1, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
  have nd := x.1
  rw [← List.append_assoc, List.nodup_append] at nd
  rcases drop_spec n (H := s.cells) (t := cons u nil) (vs := [v]) (A := D) rfl ⟨v, [], D, [], rfl, by simp, i, rfl, h2, rfl, rfl⟩ nd.2.1 with e | ⟨H', e, o, d⟩
  · simp [e]
  simp only [e, ok_bind, sim_ok]
  have ne : ∀ z, z ∈ A ++ C → z ∉ D := fun z hz hd => nd.2.2 z hz z hd rfl
  refine ⟨l1, list_init l2, fun z hz => ?_, A, C, a.congr fun z hz => o z (ne z (by simp [hz])), h1.congr fun z hz => o z (ne z (by simp [hz])), nd.1, fun z => ?_⟩
  · by_cases hd : z ∈ D
    · exact d z hd
    · exact (o z hd).trans (f z hz)
  · by_cases hd : z ∈ D
    · simp only [d z hd, ne_eq, not_true_eq_false, false_iff]; exact fun hz => ne z hz hd
    · dsimp only; rw [o z hd, x.2 z]; simp [hd]

/-- Reading at a place. -/
theorem at_sim {s us vs ts} (h : Live s us vs ts) (p : Path) :
    Sim (idx s.stack p.1 >>= fun v => walk s.cells v p.2) (ts.at' p) fun v u => u.isVal ∧ ∃ B, Holds s.cells u [v] B := by
  obtain ⟨l1, l2, f, A, B, a, b, x⟩ := h
  refine (idx_sim p.1 l2 b).bind fun v u _ _ ⟨i, _, C, _, _, hu, _⟩ => ?_
  exact (walk_sim i hu).imp fun _ _ _ _ ⟨a, b, c, _⟩ => ⟨a, b, c⟩

theorem copy_sim {s us vs ts} (h : Live s us vs ts) (p : Path) : Sim (heap.copy s p) (trees.copy ts p) Eq := by
  have := at_sim h p
  have e : heap.copy s p = ((idx s.stack p.1 >>= fun v => walk s.cells v p.2) >>= fun v => match v with
    | .word n => ok n | .gone => fault | .ptr _ => wrong) := by
    simp only [heap]; cases idx s.stack p.1 <;> rfl
  rw [e]
  refine this.bind fun v u _ _ ⟨i, B, b⟩ => ?_
  cases u with
  | word n => simp [Holds] at b; simp [b.1, asWord]
  | gone => simp [asWord]
  | node c fs => obtain ⟨a, _, _, e, _⟩ := b; simp at e; simp [e, asWord]
  | nil | cons _ _ => simp [isVal] at i

theorem look_sim {s us vs ts} (h : Live s us vs ts) (p : Path) : Sim (heap.look s p) (trees.look ts p) Eq := by
  have := at_sim h p
  have e : heap.look s p = ((idx s.stack p.1 >>= fun v => walk s.cells v p.2) >>= fun v => match v with
    | .word n => ok (n, 0) | .gone => fault | .ptr a => do
      let c ← load s.cells a
      ok (c.1, c.2.length)) := by
    simp only [heap]; cases idx s.stack p.1 <;> rfl
  rw [e]
  refine this.bind fun v u _ _ ⟨i, B, b⟩ => ?_
  cases u with
  | word n => simp [Holds] at b; simp [b.1, asCon]
  | gone => simp [asCon]
  | node c fs =>
    obtain ⟨a, ws, _, e, _, e3, l, b⟩ := b
    simp at e; subst e
    simp [asCon, load, e3, b.length l]
  | nil | cons _ _ => simp [isVal] at i

/-- What a step returns, next to what the code held before. -/
abbrev Returns (us : Tree) (vs : List Val) (r : Val × Heap) (q : Tree × Tree) : Prop := Live r.2 (cons q.1 us) (r.1 :: vs) q.2

theorem Live.word {s us vs ts} (h : Live s us vs ts) (n : Nat) : Returns us vs (.word n, s) (.word n, ts) := by
  obtain ⟨l1, l2, f, A, B, a, b, x⟩ := h
  exact ⟨l1, l2, f, A, B, ⟨.word n, vs, [], A, rfl, rfl, rfl, l1, ⟨rfl, rfl⟩, a⟩, b, x⟩

theorem take_sim {s us vs ts} (h : Live s us vs ts) (p : Path) : Sim (heap.take s p) (trees.take ts p) (Returns us vs) := by
  obtain ⟨l1, l2, f, A, B, a, b, x⟩ := h
  simp only [heap, trees]
  refine (idx_sim p.1 l2 b).bind fun v u _ _ ⟨i, B1, C, B2, e, hu, put⟩ => ?_
  subst e
  have nd := x.1
  simp only [List.nodup_append, List.mem_append] at nd
  obtain ⟨_, ⟨⟨_, nc, n1⟩, _, n2⟩, n3⟩ := nd
  refine (cut_sim i hu nc).bind fun ⟨w, y, H⟩ ⟨w', y'⟩ _ _ ⟨i1, i2, ⟨E, F, h1, h2, pm⟩, o, d⟩ => ?_
  dsimp only at *
  refine ⟨l1, list_set _ _ l2, fun z hz => (d z).2 (f z hz), E ++ A, B1 ++ F ++ B2, ?_, ?_, ?_⟩
  · exact ⟨w, vs, E, A, rfl, rfl, i1, l1, h1, a.congr fun z hz => o z fun hc => n3 z hz z (.inl (.inr hc)) rfl⟩
  · exact put _ _ _ _ i2 h2 fun z hz => o z fun hc => hz.elim (fun hb => n1 z hb z hc rfl) fun hb => n2 z (.inr hc) z hb rfl
  · have x' : Exact H (A ++ (B1 ++ C ++ B2)) := ⟨x.1, fun z => by rw [← x.2 z]; exact not_congr (d z)⟩
    refine x'.perm ?_
    rw [List.perm_iff_count] at pm ⊢
    intro z
    have := pm z
    simp only [List.count_append] at this ⊢
    omega

theorem wipe_sim {s us vs ts} (h : Live s us vs ts) (n k : Nat) :
    Sim (heap.wipe n s k) (trees.wipe n ts k) fun s' ts' => Live s' us vs ts' := by
  obtain ⟨l1, l2, f, A, B, a, b, x⟩ := h
  simp only [heap, trees]
  refine (idx_sim k l2 b).bind fun v u _ _ ⟨i, B1, C, B2, e, hu, put⟩ => ?_
  subst e
  have nd := x.1
  simp only [List.nodup_append, List.mem_append] at nd
  obtain ⟨na, ⟨⟨nb1, nc, n1⟩, nb2, n2⟩, n3⟩ := nd
  rcases drop_spec n (H := s.cells) (t := cons u nil) (vs := [v]) (A := C) rfl ⟨v, [], C, [], rfl, by simp, i, rfl, hu, rfl, rfl⟩ nc with e | ⟨H', e, o, d⟩
  · simp [e]
  simp only [e, ok_bind, sim_ok]
  have h1 : ∀ z, z ∈ A → z ∉ C := fun z hz hc => n3 z hz z (.inl (.inr hc)) rfl
  have h2 : ∀ z, z ∈ B1 ∨ z ∈ B2 → z ∉ C := fun z hz hc => hz.elim (fun hb => n1 z hb z hc rfl) fun hb => n2 z (.inr hc) z hb rfl
  refine ⟨l1, list_set _ _ l2, fun z hz => ?_, A, B1 ++ [] ++ B2, a.congr fun z hz => o z (h1 z hz),
    put _ _ _ _ rfl ⟨rfl, rfl⟩ fun z hz => o z (h2 z hz), ?_, fun z => ?_⟩
  · by_cases hc : z ∈ C
    · exact d z hc
    · exact (o z hc).trans (f z hz)
  · simp only [List.append_nil, List.nodup_append, List.mem_append]
    exact ⟨na, ⟨nb1, nb2, fun y hy w hw => n2 y (.inl hy) w hw⟩, fun y hy w hw => n3 y hy w (hw.imp .inl id)⟩
  · by_cases hc : z ∈ C
    · simp only [d z hc, ne_eq, not_true_eq_false, false_iff]
      simp only [List.append_nil, List.mem_append]
      exact fun hz => hz.elim (fun q => h1 z q hc) fun q => h2 z q hc
    · dsimp only; rw [o z hc, x.2 z]; simp [hc]

theorem clone_sim {s us vs ts} (h : Live s us vs ts) (n : Nat) (p : Path) :
    Sim (heap.clone n s p) (trees.clone n ts p) (Returns us vs) := by
  have g := at_sim h p
  have e : heap.clone n s p = ((idx s.stack p.1 >>= fun v => walk s.cells v p.2) >>= fun v => do
    let (vs, H, i) ← dup n s.cells s.next [v]
    match vs with
    | [v] => ok (v, { s with cells := H, next := i })
    | _ => wrong) := by simp only [heap]; cases idx s.stack p.1 <;> rfl
  rw [e]
  refine g.bind fun v u _ _ ⟨i, C, c⟩ => ?_
  obtain ⟨l1, l2, f, A, B, a, b, x⟩ := h
  by_cases w : u.whole
  case neg => simp [w]
  simp only [w, if_true]
  rcases dup_spec n (t := cons u nil) (vs := [v]) (A := C) rfl (by simp [whole, w]) ⟨v, [], C, [], rfl, by simp, i, rfl, c, rfl, rfl⟩ f with e | ⟨ws, H, j, D, e, k1, k2, k3, k4, k5, k6⟩
  · simp [e]
  obtain ⟨v', _, D1, _, rfl, rfl, _, _, k1, rfl, rfl⟩ := k1
  simp only [e, ok_bind, sim_ok]
  have old : ∀ z, z ∈ A ++ B → z < s.next := fun z hz => Nat.lt_of_not_le fun k => (x.2 z).2 hz (f z k)
  simp only [List.append_nil] at k2 k6
  refine ⟨l1, l2, k5, D1 ++ A, B, ⟨v', vs, D1, A, rfl, rfl, i, l1, k1, a.congr fun z hz => k4 z (old z (by simp [hz]))⟩, b.congr fun z hz => k4 z (old z (by simp [hz])), ?_, fun z => ?_⟩
  · rw [List.append_assoc]
    exact List.nodup_append.2 ⟨k2, x.1, fun z hz y hy e => by subst e; have := (k6 z).1 hz; have := old z hy; omega⟩
  · rw [List.append_assoc, List.mem_append, k6]
    by_cases hz : z < s.next
    · dsimp only; rw [k4 z hz, x.2 z]; exact ⟨.inr, fun h => h.resolve_left (by omega)⟩
    · by_cases hj : z < j
      · exact ⟨fun _ => .inl ⟨by omega, hj⟩, fun _ => k1.used z ((k6 z).2 ⟨by omega, hj⟩)⟩
      · simp only [k5 z (by omega), ne_eq, not_true_eq_false, false_iff]
        rintro (h | h)
        · omega
        · exact hz (old z h)

theorem var_sim (env : List Path) (x : Nat) : Sim (var env x) (var env x) Eq := by
  simp only [var]; cases env[x]? <;> simp

theorem give_sim {s us vs ts} (h : Live s us vs ts) (env : List Path) (a : Arg) :
    Sim (give heap env s a) (give trees env ts a) (Returns us vs) := by
  cases a with
  | word n => exact h.word n
  | lend _ => simp [give]
  | copy x =>
    refine (var_sim env x).bind fun p _ _ _ e => ?_
    subst e
    refine (copy_sim h p).bind fun k _ _ _ e => ?_
    subst e
    exact h.word k
  | move x =>
    refine (var_sim env x).bind fun p _ _ _ e => ?_
    subst e
    exact take_sim h p

theorem gives_sim (env : List Path) : ∀ {as : List Arg} {s us vs ts}, Live s us vs ts →
    Sim (gives heap env s as) (gives trees env ts as) fun r q => ∃ L M N, Holds r.2.cells (ofList q.1) r.1 L ∧ (ofList q.1).isList ∧
      Holds r.2.cells us vs M ∧ us.isList ∧ q.2.isList ∧ Holds r.2.cells q.2 r.2.stack N ∧ Exact r.2.cells (L ++ (M ++ N)) ∧
      ∀ a, r.2.next ≤ a → r.2.cells a = none
  | [], s, us, vs, ts, ⟨l1, l2, f, A, B, a, b, x⟩ => ⟨[], A, B, ⟨rfl, rfl⟩, rfl, a, l1, l2, b, x, f⟩
  | a :: as, s, us, vs, ts, h => by
    refine (give_sim h env a).bind fun ⟨v, s1⟩ ⟨u, t1⟩ _ _ h1 => ?_
    refine (gives_sim env h1).bind fun ⟨ws, s2⟩ ⟨w, t2⟩ _ _ ⟨L, M, N, k1, k2, ⟨v', vs', C, D, e, e2, i, l, m1, m2⟩, _, k5, k6, k7, k8⟩ => ?_
    subst e2
    simp at e; obtain ⟨rfl, rfl⟩ := e
    refine ⟨C ++ L, D, N, ⟨v, ws, C, L, rfl, rfl, i, k2, m1, k1⟩, k2, m2, l, k5, k6, k7.perm ?_, k8⟩
    rw [List.perm_iff_count]; intro z; simp only [List.count_append]; omega

theorem pass_sim (env : List Path) : ∀ {as : List Arg} {s us vs ts}, Live s us vs ts →
    Sim (pass heap env s as) (pass trees env ts as) fun r q => r.1 = q.1 ∧ Live r.2 us vs q.2
  | [], _, _, _, _, h => ⟨rfl, h⟩
  | a :: as, s, us, vs, ts, h => by
    by_cases g : a.gives
    · have key : ∀ {V M : Type} (m : Mem V M) (s : M), pass m env s (a :: as) = (do
          let (v, s) ← give m env s a
          let (ps, s') ← pass m env (m.push s v) as
          ok ((m.size s, []) :: ps, s')) := by intros; cases a <;> first | rfl | simp [Arg.gives] at g
      rw [key, key]
      refine (give_sim h env a).bind fun ⟨v, s1⟩ ⟨u, t1⟩ _ _ h1 => ?_
      refine (pass_sim env h1.push).bind fun ⟨ps, s2⟩ ⟨qs, t2⟩ _ _ ⟨e, h2⟩ => ?_
      have : heap.size s1 = trees.size t1 := h1.length
      exact ⟨by simpa [this] using e, h2⟩
    · cases a with
      | word _ | copy _ | move _ => simp [Arg.gives] at g
      | lend x =>
      refine (var_sim env x).bind fun p _ _ _ e => ?_
      subst e
      refine (pass_sim env h).bind fun ⟨ps, s2⟩ ⟨qs, t2⟩ _ _ ⟨e, h2⟩ => ?_
      exact ⟨by simpa using e, h2⟩

theorem reads_sim {s us vs ts} (h : Live s us vs ts) (env : List Path) : ∀ xs : List Nat,
    Sim (reads heap env s xs) (reads trees env ts xs) Eq
  | [] => rfl
  | x :: xs => by
    refine (var_sim env x).bind fun p _ _ _ e => ?_
    subst e
    refine (copy_sim h p).bind fun k _ _ _ e => ?_
    subst e
    refine (reads_sim h env xs).bind fun ks _ _ _ e => ?_
    subst e; rfl

theorem pops_sim (n : Nat) : ∀ (k : Nat) {s us vs ts}, Live s us vs ts →
    Sim (pops heap n k s) (pops trees n k ts) fun s' ts' => Live s' us vs ts'
  | 0, _, _, _, _, h => h
  | k + 1, _, _, _, _, h => (pop_sim n h).bind fun _ _ _ _ h => pops_sim n k h

theorem eval_sim (P : Prog) : ∀ (n : Nat) (e : Exp) (env : List Path) {s us vs ts}, Live s us vs ts →
    Sim (eval heap P n e env s) (eval trees P n e env ts) (Returns us vs)
  | 0, _, _, _, _, _, _, _ => trivial
  | n + 1, e, env, s, us, vs, ts, h => by
    cases e with
    | word k => exact h.word k
    | fail | lost => trivial
    | copy x =>
      refine (var_sim env x).bind fun p _ _ _ e => ?_
      subst e
      refine (copy_sim h p).bind fun k _ _ _ e => ?_
      subst e
      exact h.word k
    | move x =>
      refine (var_sim env x).bind fun p _ _ _ e => ?_
      subst e
      exact take_sim h p
    | clone x =>
      refine (var_sim env x).bind fun p _ _ _ e => ?_
      subst e
      exact clone_sim h n p
    | op k xs =>
      refine (reads_sim h env xs).bind fun ks _ _ _ e => ?_
      subst e
      exact h.word _
    | con c as =>
      refine (gives_sim env h).bind fun ⟨ws, s1⟩ ⟨w, t1⟩ _ _ ⟨L, M, N, k1, k2, k3, k4, k5, k6, k7, k8⟩ => ?_
      dsimp only at *
      have new : s1.next ∉ L ++ (M ++ N) := fun hz => (k7.2 _).2 hz (k8 _ (Nat.le_refl _))
      have ne : ∀ z, z ∈ L ++ (M ++ N) → (s1.cells.put s1.next (some (c, ws))) z = s1.cells z := fun z hz => by
        have : z ≠ s1.next := fun e => new (e ▸ hz)
        simp [Cells.put, this]
      refine ⟨k4, k5, fun z hz => ?_, s1.next :: L ++ M, N, ?_, k6.congr fun z hz => ne z (by simp [hz]), ?_, fun z => ?_⟩
      · have hz : s1.next + 1 ≤ z := hz
        have : z ≠ s1.next := by omega
        simp only [heap, Cells.put, this, if_false]; exact k8 z (by omega)
      · refine ⟨.ptr s1.next, vs, s1.next :: L, M, rfl, rfl, rfl, k4, ?_, k3.congr fun z hz => ne z (by simp [hz])⟩
        exact ⟨s1.next, ws, L, rfl, rfl, by simp [heap, Cells.put], k2, k1.congr fun z hz => ne z (by simp [hz])⟩
      · have := List.nodup_cons.2 ⟨new, k7.1⟩
        simpa using this
      · have e : (s1.next :: L ++ M) ++ N = s1.next :: (L ++ (M ++ N)) := by simp
        rw [e, List.mem_cons]
        by_cases hz : z = s1.next
        · simp [heap, Cells.put, hz]
        · simp only [heap, Cells.put, hz, if_false, false_or]; exact k7.2 z
    | alias x b =>
      refine (var_sim env x).bind fun p _ _ _ e => ?_
      subst e
      exact eval_sim P n b _ h
    | free x b =>
      refine (var_sim env x).bind fun p _ _ _ e => ?_
      subst e
      exact (wipe_sim h n p.1).bind fun _ _ _ _ h1 => eval_sim P n b _ h1
    | cases x lo bs =>
      refine (var_sim env x).bind fun p _ _ _ e => ?_
      subst e
      refine (look_sim h p).bind fun ⟨c, k⟩ _ _ _ e => ?_
      subst e
      dsimp only
      cases bs.from lo c with
      | none => trivial
      | some jb =>
        dsimp only
        split
        · exact eval_sim P n _ _ h
        · trivial
    | own e b =>
      refine (eval_sim P n e env h).bind fun ⟨v, s1⟩ ⟨u, t1⟩ _ _ h1 => ?_
      have z : heap.size s1 = trees.size t1 := h1.length
      dsimp only
      rw [z]
      refine (eval_sim P n b _ h1.push).bind fun ⟨r, s2⟩ ⟨w, t2⟩ _ _ h2 => ?_
      exact (pop_sim n h2).bind fun s3 t3 _ _ h3 => h3
    | call f as =>
      simp only [eval]
      cases P.defs[f]? with
      | none => trivial
      | some d =>
      refine (pass_sim env h).bind fun ⟨ps, s1⟩ ⟨qs, t1⟩ _ _ ⟨e, h1⟩ => ?_
      dsimp only at e; subst e
      refine (eval_sim P n d.body _ h1).bind fun ⟨r, s2⟩ ⟨w, t2⟩ _ _ h2 => ?_
      have z : heap.size s = trees.size ts := h.length
      have z2 : heap.size s2 = trees.size t2 := h2.length
      dsimp only
      rw [z, z2]
      exact (pops_sim n _ h2).bind fun s3 t3 _ _ h3 => h3

def Heap.empty : Heap := ⟨fun _ => none, 0, []⟩

/-- An accepted program never uses a block after it was freed or a value after it was moved, and
never frees a block twice. When function `f` without parameters returns `v`, the blocks in use
are those of `v`, each owned once. -/
theorem memory_safe {P : Prog} (h : P.check = true) (n f : Nat) (e : P.sig[f]? = some []) :
    Safe (eval heap P n (.call f []) [] .empty) fun r =>
      r.2.stack = [] ∧ ∃ t A, t.whole ∧ Holds r.2.cells t [r.1] A ∧ A.Nodup ∧ ∀ a, r.2.cells a ≠ none ↔ a ∈ A := by
  have F : Frame [] [] [] nil := ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩
  have S := check_sound h n (e := .call f []) (own := []) (Γ := []) (ρ := []) (env := []) (M := []) (M' := []) (ts := nil)
    (by simp [check, checkArgs, e]) F (by intro x r q k; simp at k)
  have T := eval_sim P n (.call f []) [] (s := .empty) (us := nil) (vs := []) (ts := nil)
    ⟨rfl, rfl, fun _ _ => rfl, [], [], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp, by simp [Heap.empty]⟩
  cases q : eval trees P n (.call f []) [] nil with
  | fault => rw [q] at S; exact S.elim
  | wrong | out | lost => rw [q] at T; cases g : eval heap P n (.call f []) [] .empty <;> simp_all [Sim, Safe]
  | ok b =>
    rw [q] at S T
    cases g : eval heap P n (.call f []) [] .empty with
    | fault | wrong | lost => rw [g] at T; exact T.elim
    | out => trivial
    | ok a =>
      rw [g] at T
      obtain ⟨w, S⟩ := S
      obtain ⟨_, _, _, A, B, ⟨v, ws, C, D, e1, rfl, i, _, h1, rfl, rfl⟩, b', x⟩ := T
      simp at e1; subst e1
      have z : b.2 = nil := by
        have l := S.frame.list
        have := S.same.1
        cases k : b.2 <;> simp_all [isList, size]
      rw [z] at b'
      obtain ⟨z1, rfl⟩ := b'
      exact ⟨z1, b.1, C, w, h1, by simpa using x.1, by simpa using x.2⟩

/-! ## Examples -/

/-- `append(own xs, borrow ys)` for lists with `cons` as constructor 1. -/
def append : Def := ⟨[true, false], .cases 0 0 (.cons 0 (.clone 1)
  (.cons 2 (.own (.call 0 [.move 1, .lend 3]) (.con 1 [.move 1, .move 0])) .nil))⟩
/-- `let xs = [5]; append(xs.clone, xs)`, and without `clone` if `kept` is false. -/
def twice (kept : Bool) : Prog :=
  ⟨[append, ⟨[], .own (.con 1 [.word 5, .word 0]) (.own (if kept then .clone 0 else .word 0)
    (.call 0 [.move (if kept then 0 else 1), .lend 1]))⟩], fun _ _ => 0⟩

example : (twice true).check = true := by decide +kernel
example : (twice false).check = false := by decide +kernel
/-- The program that the checker rejects does fail in the heap. -/
example : (match eval heap (twice false) 20 (.call 1 []) [] .empty with | .fault => true | _ => false) = true := by
  decide +kernel
example : (match eval heap (twice true) 20 (.call 1 []) [] .empty with | .ok _ => true | _ => false) = true := by
  decide +kernel

/-- `let xs = [5]; f(ys)` frees `xs` first. `f(xs)` cannot do that. -/
def early (lend : Bool) : Prog :=
  ⟨[⟨[false], .word 0⟩, ⟨[], .own (.con 1 [.word 5]) (.own (.con 1 [.word 6]) (.free 1 (.call 0 [.lend (if lend then 1 else 0)])))⟩], fun _ _ => 0⟩
example : (early false).check = true := by decide +kernel
example : (early true).check = false := by decide +kernel
end Tautic.Owned
