import Tautic.OwnedCode
/-! The checker accepts no code that uses a moved value. -/
namespace Tautic.Owned
open Res Tree

theorem bind_ok {α β : Type} {r : Res α} {f : α → Res β} {b : β} (h : (r >>= f) = ok b) :
    ∃ a, r = ok a ∧ f a = ok b := by cases r <;> simp_all
theorem bind_fault {α β : Type} {r : Res α} {f : α → Res β} (h : (r >>= f) = fault) :
    r = fault ∨ ∃ a, r = ok a ∧ f a = fault := by cases r <;> simp_all

namespace Tree
theorem idx_lt : ∀ {t : Tree} {k u}, t.idx k = ok u → k < t.size
  | cons _ _, 0, _, _ => by simp [size]
  | cons _ t, k + 1, u, h => by have := idx_lt (t := t) (k := k) (u := u) (by simpa [idx] using h); simp [size]; omega
  | word _, _, _, h | gone, _, _, h | node _ _, _, _, h | nil, _, _, h => by simp [idx] at h
theorem idx_not_fault : ∀ {t : Tree} {k}, t.idx k ≠ fault
  | cons _ _, 0 => by simp [idx]
  | cons _ t, k + 1 => by simpa [idx] using idx_not_fault (t := t) (k := k)
  | word _, _ | gone, _ | node _ _, _ | nil, _ => by simp [idx]
theorem idx_not_out : ∀ {t : Tree} {k}, t.idx k ≠ out
  | cons _ _, 0 => by simp [idx]
  | cons _ t, k + 1 => by simpa [idx] using idx_not_out (t := t) (k := k)
  | word _, _ | gone, _ | node _ _, _ | nil, _ => by simp [idx]
theorem size_set : ∀ (t : Tree) (k u), (t.set k u).size = t.size
  | cons _ _, 0, _ => by simp [set, size]
  | cons _ t, k + 1, u => by simp [set, size, size_set t k u]
  | word _, _, _ | gone, _, _ | node _ _, _, _ | nil, _, _ => by simp [set]
theorem idx_set_ne : ∀ (t : Tree) (k j u), k ≠ j → (t.set k u).idx j = t.idx j
  | cons _ _, 0, 0, _, h => absurd rfl h
  | cons _ _, 0, j + 1, _, _ => by simp [set, idx]
  | cons _ _, k + 1, 0, _, _ => by simp [set, idx]
  | cons _ t, k + 1, j + 1, u, h => by simp [set, idx, idx_set_ne t k j u (by omega)]
  | word _, _, _, _, _ | gone, _, _, _, _ | node _ _, _, _, _, _ | nil, _, _, _, _ => by simp [set]
theorem idx_set : ∀ {t : Tree} {k v} (u), t.idx k = ok v → (t.set k u).idx k = ok u
  | cons _ _, 0, _, _, _ => by simp [set, idx]
  | cons _ t, k + 1, v, u, h => by simpa [set, idx] using idx_set (t := t) (k := k) (v := v) u (by simpa [idx] using h)
  | word _, _, _, _, h | gone, _, _, _, h | node _ _, _, _, _, h | nil, _, _, _, h => by simp [idx] at h

/-- A stack or a list of fields. -/
def isList : Tree → Bool
  | nil => true
  | cons _ t => t.isList
  | _ => false
theorem size_add : ∀ {t : Tree} (u), t.isList → (t.add u).size = t.size + 1
  | nil, _, _ => by simp [add, size]
  | cons _ t, u, h => by simp [add, size, size_add (t := t) u (by simpa [isList] using h)]
theorem list_add : ∀ {t : Tree} (u), t.isList → (t.add u).isList
  | nil, _, _ => by simp [add, isList]
  | cons _ t, u, h => by simpa [add, isList] using list_add (t := t) u (by simpa [isList] using h)
theorem list_set : ∀ {t : Tree} (k u), t.isList → (t.set k u).isList
  | nil, _, _, _ => by simp [set, isList]
  | cons _ t, 0, _, h => by simpa [set, isList] using h
  | cons _ t, k + 1, u, h => by simpa [set, isList] using list_set (t := t) k u (by simpa [isList] using h)
theorem idx_add_lt : ∀ {t : Tree} (u) {k}, k < t.size → (t.add u).idx k = t.idx k
  | cons _ _, _, 0, _ => by simp [add, idx]
  | cons _ t, u, k + 1, h => by simpa [add, idx] using idx_add_lt (t := t) u (k := k) (by simp [size] at h; omega)
theorem idx_add : ∀ {t : Tree} (u), t.isList → (t.add u).idx t.size = ok u
  | nil, _, _ => by simp [add, idx, size]
  | cons _ t, u, h => by simpa [add, idx, size] using idx_add (t := t) u (by simpa [isList] using h)
theorem size_init : ∀ {t : Tree}, t.isList → t.init.size = t.size - 1
  | nil, _ => by simp [init, size]
  | cons _ nil, _ => by simp [init, size]
  | cons _ (cons a t), h => by
    have := size_init (t := cons a t) (by simpa [isList] using h)
    simp [init, size] at this ⊢; exact this
theorem list_init : ∀ {t : Tree}, t.isList → t.init.isList
  | nil, _ => by simp [init, isList]
  | cons _ nil, _ => by simp [init, isList]
  | cons _ (cons a t), h => by
    simpa [init, isList] using list_init (t := cons a t) (by simpa [isList] using h)
theorem idx_init : ∀ {t : Tree} {k}, t.isList → k + 1 < t.size → t.init.idx k = t.idx k
  | nil, _, _, h => by simp [size] at h
  | cons _ nil, _, _, h => by simp [size] at h
  | cons _ (cons _ _), 0, _, _ => by simp [init, idx]
  | cons _ (cons a t), k + 1, h, hk => by
    simpa [init, idx] using idx_init (t := cons a t) (k := k) (by simpa [isList] using h) (by simp [size] at hk ⊢; omega)

theorem whole_idx : ∀ {t : Tree} {k u}, t.whole → t.idx k = ok u → u.whole
  | cons _ _, 0, _, h, e => by simp [idx, whole] at h e; exact e ▸ h.1
  | cons _ t, k + 1, u, h, e => by
    simp [idx, whole] at h e; exact whole_idx (t := t) (k := k) h.2 e
  | word _, _, _, _, h | gone, _, _, _, h | node _ _, _, _, _, h | nil, _, _, _, h => by simp [idx] at h
theorem whole_walk : ∀ {p : List Nat} {t u : Tree}, t.whole → t.walk p = ok u → u.whole
  | [], _, _, h, e => by simp [walk] at e; exact e ▸ h
  | k :: p, node _ fs, u, h, e => by
    simp only [walk] at e
    obtain ⟨w, e1, e2⟩ := bind_ok e
    exact whole_walk (whole_idx (by simpa [whole] using h) e1) e2
  | _ :: _, word _, _, _, e | _ :: _, gone, _, _, e | _ :: _, nil, _, _, e | _ :: _, cons _ _, _, _, e => by simp [walk] at e
theorem walk_nil (t : Tree) : t.walk [] = ok t := by cases t <;> rfl
theorem walk_append : ∀ (p : List Nat) (t : Tree) (q), t.walk (p ++ q) = (t.walk p >>= fun u => u.walk q)
  | [], t, q => by simp [walk_nil]
  | k :: p, node _ fs, q => by
    simp only [List.cons_append, walk]
    cases fs.idx k <;> simp [walk_append p]
  | _ :: _, word _, _ | _ :: _, gone, _ | _ :: _, nil, _ | _ :: _, cons _ _, _ => by simp [walk]
/-- A walk fails only at a gap on its way. -/
theorem walk_fault : ∀ {p : List Nat} {t : Tree}, t.walk p = fault → ∃ q, q <+: p ∧ t.walk q = ok gone
  | [], t, h => by simp [walk_nil] at h
  | k :: p, node c fs, h => by
    simp only [walk] at h
    rcases bind_fault h with h | ⟨w, e, h⟩
    · exact absurd h idx_not_fault
    · obtain ⟨q, hq, hw⟩ := walk_fault h
      exact ⟨k :: q, by simpa using hq, by simp [walk, e, hw]⟩
  | _ :: _, gone, _ => ⟨[], by simp, rfl⟩
  | _ :: _, word _, h | _ :: _, nil, h | _ :: _, cons _ _, h => by simp [walk] at h


theorem cut_spec : ∀ {p : List Nat} {t u t' : Tree}, t.cut p = ok (u, t') → t.walk p = ok u ∧ u ≠ gone ∧
    ∀ q w, t'.walk q = ok w → p <+: q ∨ (q <+: p ∧ w ≠ gone) ∨ (¬ q <+: p ∧ t.walk q = ok w)
  | [], t, u, t', h => by
    have : t = u ∧ t ≠ gone := by
      cases t <;> simp [cut] at h <;> exact ⟨h.1, by simp⟩
    exact ⟨by rw [walk_nil, this.1], this.1 ▸ this.2, fun q w _ => .inl (by simp)⟩
  | k :: p, node c fs, u, t', h => by
    simp only [cut] at h
    obtain ⟨w, e1, h⟩ := bind_ok h
    obtain ⟨⟨u', w'⟩, e2, h⟩ := bind_ok h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a, b, d⟩ := cut_spec e2
    refine ⟨by simp [walk, e1, a], b, fun q x hx => ?_⟩
    match q with
    | [] => exact .inr (.inl ⟨by simp, by simp [walk_nil] at hx; simp [← hx]⟩)
    | j :: q =>
      by_cases hj : k = j
      · subst hj
        simp only [walk, idx_set w' e1, ok_bind] at hx
        simpa [walk, e1] using d q x hx
      · simp only [walk, idx_set_ne _ _ _ _ hj] at hx
        exact .inr (.inr ⟨by simp [Ne.symm hj], by simpa only [walk] using hx⟩)
  | _ :: _, word _, _, _, h | _ :: _, gone, _, _, h | _ :: _, nil, _, _, h | _ :: _, cons _ _, _, _, h => by simp [cut] at h
theorem cut_fault : ∀ {p : List Nat} {t : Tree}, t.cut p = fault → ∃ q, q <+: p ∧ t.walk q = ok gone
  | [], t, h => by cases t <;> simp_all [cut, walk_nil]
  | k :: p, node c fs, h => by
    simp only [cut] at h
    rcases bind_fault h with h | ⟨w, e, h⟩
    · exact absurd h idx_not_fault
    · rcases bind_fault h with h | ⟨_, _, h⟩
      · obtain ⟨q, hq, hw⟩ := cut_fault h
        exact ⟨k :: q, by simpa using hq, by simp [walk, e, hw]⟩
      · simp at h
  | _ :: _, gone, _ => ⟨[], by simp, rfl⟩
  | _ :: _, word _, h | _ :: _, nil, h | _ :: _, cons _ _, h => by simp [cut] at h
theorem whole_list : ∀ {ts : List Tree}, (∀ t ∈ ts, t.whole) → (ofList ts).whole
  | [], _ => rfl
  | t :: ts, h => by
    simp [ofList, whole, h t (by simp), whole_list (ts := ts) (fun u hu => h u (by simp [hu]))]
end Tree

/-- `r` is no memory error, and a result satisfies `Q`. -/
def Safe {α : Type} (r : Res α) (Q : α → Prop) : Prop :=
  match r with
  | ok a => Q a
  | fault => False
  | _ => True
@[simp] theorem safe_ok {α : Type} (a : α) (Q : α → Prop) : Safe (ok a) Q = Q a := rfl
@[simp] theorem safe_fault {α : Type} (Q : α → Prop) : Safe fault Q = False := rfl
@[simp] theorem safe_wrong {α : Type} (Q : α → Prop) : Safe wrong Q = True := rfl
@[simp] theorem safe_lost {α : Type} (Q : α → Prop) : Safe lost Q = True := rfl
@[simp] theorem safe_out {α : Type} (Q : α → Prop) : Safe out Q = True := rfl
theorem Safe.bind {α β : Type} {r : Res α} {f : α → Res β} {Q : α → Prop} {R : β → Prop}
    (h : Safe r Q) (g : ∀ a, r = ok a → Q a → Safe (f a) R) : Safe (r >>= f) R := by
  cases r <;> simp_all [Safe]
theorem Safe.imp {α : Type} {r : Res α} {Q R : α → Prop} (h : Safe r Q) (g : ∀ a, r = ok a → Q a → R a) : Safe r R := by
  cases r <;> simp_all [Safe]
theorem Safe.of {α : Type} {r : Res α} {Q : α → Prop} (h : r ≠ fault) (g : ∀ a, r = ok a → Q a) : Safe r Q := by
  cases r <;> simp_all [Safe]

/-- What the checker knows about the places `ρ` of the roots. -/
structure Frame (own : List Bool) (ρ : List Path) (M : List Path) (ts : Tree) : Prop where
  list : ts.isList
  len : ρ.length = own.length
  bound : ∀ (r s : Nat) (p : List Nat), ρ[r]? = some (s, p) → s < ts.size
  root : ∀ (r s : Nat) (p : List Nat), ρ[r]? = some (s, p) → ts.at' (s, p) ≠ fault
  slot : ∀ r : Nat, own[r]? = some true → ∃ s, ρ[r]? = some (s, [])
  sep : ∀ (r r' s : Nat) (p : List Nat), own[r]? = some true → ρ[r]? = some (s, []) → ρ[r']? = some (s, p) → r = r'
  gaps : ∀ (r s : Nat) (p : List Nat), ρ[r]? = some (s, p) → ∀ q t, ts.at' (s, p ++ q) = ok t →
    (t = gone → ∃ m, (r, m) ∈ M ∧ m <+: q) ∧ (t.whole = false → ∃ m, (r, m) ∈ M ∧ (m <+: q ∨ q <+: m))

/-- `env` has the places that `Γ` describes. -/
def Env (Γ ρ env : List Path) : Prop :=
  ∀ (x r : Nat) (q : List Nat), Γ[x]? = some (r, q) → ∃ s p, ρ[r]? = some (s, p) ∧ env[x]? = some (s, p ++ q)

/-- Only slots of the function itself changed. -/
def Same (own : List Bool) (ρ : List Path) (ts ts' : Tree) : Prop :=
  ts'.size = ts.size ∧ ∀ s, s < ts.size → (∀ r : Nat, own[r]? = some true → ρ[r]? ≠ some (s, [])) → ts'.idx s = ts.idx s

theorem Same.refl (own ρ ts) : Same own ρ ts ts := ⟨rfl, fun _ _ _ => rfl⟩
theorem Same.trans {own ρ a b c} (h : Same own ρ a b) (g : Same own ρ b c) : Same own ρ a c :=
  ⟨g.1.trans h.1, fun s hs k => (g.2 s (h.1 ▸ hs) k).trans (h.2 s hs k)⟩

theorem Frame.mono {own ρ M M' ts} (F : Frame own ρ M ts) (h : ∀ m ∈ M, m.1 < own.length → m ∈ M') : Frame own ρ M' ts := by
  refine { F with gaps := fun r s p e q t ht => ?_ }
  have hr : r < own.length := F.len ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨a, b⟩ := F.gaps r s p e q t ht
  exact ⟨fun k => let ⟨m, x, y⟩ := a k; ⟨m, h _ x hr, y⟩, fun k => let ⟨m, x, y⟩ := b k; ⟨m, h _ x hr, y⟩⟩

theorem present_iff {M : List Path} {r q} : present M (r, q) ↔ ∀ m, (r, m) ∈ M → ¬ m <+: q := by
  simp only [present, starts, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  constructor
  · intro h m hm hq
    have := h _ hm
    simp [List.isPrefixOf_iff_prefix.2 hq] at this
  · rintro h ⟨r', m⟩ hm
    by_cases e : r' = r
    · subst e
      exact .inr (Bool.eq_false_iff.2 fun k => h m hm (List.isPrefixOf_iff_prefix.1 k))
    · exact .inl (by simp [e])
theorem intact_iff {M : List Path} {r q} : intact M (r, q) ↔ ∀ m, (r, m) ∈ M → ¬ m <+: q ∧ ¬ q <+: m := by
  simp only [intact, starts, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff]
  constructor
  · intro h m hm
    have := h _ hm
    simp only [beq_self_eq_true, Bool.true_eq_false, false_or] at this
    exact ⟨fun k => by simp [List.isPrefixOf_iff_prefix.2 k] at this, fun k => by simp [List.isPrefixOf_iff_prefix.2 k] at this⟩
  · rintro h ⟨r', m⟩ hm
    by_cases e : r' = r
    · subst e
      exact .inr ⟨Bool.eq_false_iff.2 fun k => (h m hm).1 (List.isPrefixOf_iff_prefix.1 k),
        Bool.eq_false_iff.2 fun k => (h m hm).2 (List.isPrefixOf_iff_prefix.1 k)⟩
    · exact .inl (by simp [e])
theorem intact_present {M p} (h : intact M p) : present M p := by
  obtain ⟨r, q⟩ := p
  exact present_iff.2 fun m hm => (intact_iff.1 h m hm).1

theorem at_append (ts : Tree) (s : Nat) (p q : List Nat) : ts.at' (s, p ++ q) = (ts.at' (s, p) >>= fun u => u.walk q) := by
  simp only [at']
  cases ts.idx s <;> simp [walk_append]
theorem at_fault {ts : Tree} {s p} (h : ts.at' (s, p) = fault) : ∃ q, q <+: p ∧ ts.at' (s, q) = ok gone := by
  simp only [at'] at h ⊢
  rcases bind_fault h with h | ⟨w, e, h⟩
  · exact absurd h idx_not_fault
  · obtain ⟨q, a, b⟩ := walk_fault h
    exact ⟨q, a, by simp [e, b]⟩

/-- A place that is present can be read. -/
theorem Frame.present {own ρ M ts} (F : Frame own ρ M ts) {r s : Nat} {p q : List Nat} (e : ρ[r]? = some (s, p))
    (h : Owned.present M (r, q)) : Safe (ts.at' (s, p ++ q)) (· ≠ gone) := by
  have no : ∀ q', q' <+: q → ts.at' (s, p ++ q') ≠ ok gone := fun q' hq k => by
    obtain ⟨m, a, b⟩ := (F.gaps r s p e q' _ k).1 rfl
    exact present_iff.1 h m a (b.trans hq)
  refine Safe.of (fun k => ?_) fun t ht k => no q (List.prefix_refl q) (k ▸ ht)
  rw [at_append] at k
  rcases bind_fault k with k | ⟨u, a, k⟩
  · exact F.root r s p e k
  · obtain ⟨d, b, c⟩ := walk_fault k
    exact no d b (by rw [at_append, a]; exact c)

theorem Frame.intact {own ρ M ts} (F : Frame own ρ M ts) {r s : Nat} {p q : List Nat} (e : ρ[r]? = some (s, p))
    (h : Owned.intact M (r, q)) : Safe (ts.at' (s, p ++ q)) (fun t => t ≠ gone ∧ t.whole) := by
  refine (F.present e (intact_present h)).imp fun t ht g => ⟨g, ?_⟩
  cases w : t.whole with
  | true => rfl
  | false =>
    obtain ⟨m, a, b⟩ := (F.gaps r s p e q _ ht).2 w
    exact (b.elim (intact_iff.1 h m a).1 (intact_iff.1 h m a).2).elim

/-- Only the slots of the roots matter. -/
theorem Frame.transfer {own ρ M ts ts'} (F : Frame own ρ M ts) (l : ts'.isList)
    (h : ∀ (r s : Nat) (p : List Nat), ρ[r]? = some (s, p) → s < ts'.size ∧ ts'.idx s = ts.idx s) : Frame own ρ M ts' := by
  have e : ∀ (r s : Nat) (p q : List Nat), ρ[r]? = some (s, p) → ts'.at' (s, q) = ts.at' (s, q) := fun r s p q k => by
    simp only [at', (h r s p k).2]
  exact { F with
    list := l
    bound := fun r s p k => (h r s p k).1
    root := fun r s p k => by rw [e r s p p k]; exact F.root r s p k
    gaps := fun r s p k q t ht => F.gaps r s p k q t (by rwa [e r s p _ k] at ht) }

theorem Frame.push {own ρ M ts} (F : Frame own ρ M ts) (t : Tree) : Frame own ρ M (ts.add t) :=
  F.transfer (list_add t F.list) fun r s p k => by
    have := F.bound r s p k
    exact ⟨by rw [size_add t F.list]; omega, idx_add_lt t this⟩

theorem var_ok {Γ ρ env : List Path} (E : Env Γ ρ env) {x r q} (h : Γ[x]? = some (r, q)) :
    ∃ s p, ρ[r]? = some (s, p) ∧ var env x = ok (s, p ++ q) := by
  obtain ⟨s, p, a, b⟩ := E x r q h
  exact ⟨s, p, a, by simp [var, b]⟩

theorem trees_copy {own Γ ρ env M ts} (F : Frame own ρ M ts) (E : Env Γ ρ env) {x} (h : checkRead ⟨own, Γ⟩ M x) :
    Safe (var env x >>= fun p => trees.copy ts p) fun _ => True := by
  simp only [checkRead, Option.any_eq_true] at h
  obtain ⟨⟨r, q⟩, a, b⟩ := h
  obtain ⟨s, p, c, d⟩ := var_ok E a
  rw [d, ok_bind]
  refine (F.present c b).bind fun t _ ht => ?_
  cases t <;> simp_all [asWord]

/-- What a step of a function guarantees about the stack. -/
structure Step (own : List Bool) (ρ : List Path) (M : List Path) (ts ts' : Tree) : Prop where
  frame : Frame own ρ M ts'
  same : Same own ρ ts ts'

theorem trees_take {own Γ ρ env M M' ts} (F : Frame own ρ M ts) (E : Env Γ ρ env) {x}
    (h : checkMove ⟨own, Γ⟩ M x = some M') :
    Safe (var env x >>= fun p => trees.take ts p) fun r => r.1.whole ∧ Step own ρ M' ts r.2 := by
  simp only [checkMove, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r, q⟩, a, h⟩ := h
  split at h
  case isFalse => simp at h
  case isTrue g =>
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨g, i⟩ := g
  obtain ⟨s, p, c, d⟩ := var_ok E a
  obtain ⟨s', c'⟩ := F.slot r g
  obtain ⟨rfl, rfl⟩ : s = s' ∧ p = [] := by simpa [c] using c'
  rw [d, ok_bind]
  have I := F.intact c i
  simp only [List.nil_append] at I ⊢
  show Safe (ts.idx s >>= fun w => w.cut q >>= fun y => ok (y.1, ts.set s y.2)) _
  simp only [at'] at I
  cases e : ts.idx s with
  | fault => exact absurd e idx_not_fault
  | out | wrong | lost => simp
  | ok w =>
  simp only [e, ok_bind] at I ⊢
  cases e2 : w.cut q with
  | wrong | out | lost => simp
  | fault =>
    obtain ⟨d, k1, k2⟩ := cut_fault e2
    obtain ⟨m, k3, k4⟩ := (F.gaps r s [] c d gone (by simp [at', e, k2])).1 rfl
    exact (intact_iff.1 i m k3).1 (k4.trans k1)
  | ok y =>
  obtain ⟨u, w'⟩ := y
  obtain ⟨k1, k2, k3⟩ := cut_spec e2
  simp only [k1, safe_ok, ok_bind] at I ⊢
  have ne : ∀ s', s ≠ s' → (ts.set s w').idx s' = ts.idx s' := fun s' hs => idx_set_ne _ _ _ _ hs
  refine ⟨I.2, ?_, ?_⟩
  · refine { F with list := list_set _ _ F.list, bound := fun r s p k => by rw [size_set]; exact F.bound r s p k, root := ?_, gaps := ?_ }
    · intro r' s' p' k
      by_cases hs : s = s'
      · subst hs
        obtain rfl := F.sep r r' s p' g c k
        obtain rfl : [] = p' := by simpa [c] using k
        simp [at', idx_set w' e, walk_nil]
      · simp only [at', ne s' hs]; exact F.root r' s' p' k
    · intro r' s' p' k q' t ht
      by_cases hs : s = s'
      · subst hs
        obtain rfl := F.sep r r' s p' g c k
        obtain rfl : [] = p' := by simpa [c] using k
        simp only [List.nil_append, at', idx_set w' e, ok_bind] at ht
        rcases k3 q' t ht with b | ⟨b, n⟩ | ⟨b, n⟩
        · exact ⟨fun _ => ⟨q, by simp, b⟩, fun _ => ⟨q, by simp, .inl b⟩⟩
        · exact ⟨fun z => absurd z n, fun _ => ⟨q, by simp, .inr b⟩⟩
        · have := F.gaps r s [] c q' t (by simp [at', e, n])
          exact ⟨fun z => let ⟨m, a, b⟩ := this.1 z; ⟨m, by simp [a], b⟩, fun z => let ⟨m, a, b⟩ := this.2 z; ⟨m, by simp [a], b⟩⟩
      · simp only [at', ne s' hs] at ht
        have := F.gaps r' s' p' k q' t ht
        exact ⟨fun z => let ⟨m, a, b⟩ := this.1 z; ⟨m, by simp [a], b⟩, fun z => let ⟨m, a, b⟩ := this.2 z; ⟨m, by simp [a], b⟩⟩
  · exact ⟨size_set _ _ _, fun s' _ k => ne s' fun hs => k r g (hs ▸ c)⟩
/-- Freeing a slot leaves a gap, whatever was moved out of it before. -/
theorem trees_wipe {own ρ M ts} (F : Frame own ρ M ts) {r s : Nat} (n : Nat) (g : own[r]? = some true) (c : ρ[r]? = some (s, [])) :
    Safe (trees.wipe n ts s) (Step own ρ ((r, []) :: M) ts) := by
  simp only [trees]
  cases e : ts.idx s with
  | fault => exact absurd e idx_not_fault
  | out | wrong | lost => simp
  | ok w =>
  simp only [ok_bind, safe_ok]
  have ne : ∀ s', s ≠ s' → (ts.set s gone).idx s' = ts.idx s' := fun s' hs => idx_set_ne _ _ _ _ hs
  refine ⟨{ F with list := list_set _ _ F.list, bound := fun r s p k => by rw [size_set]; exact F.bound r s p k, root := ?_, gaps := ?_ },
    size_set _ _ _, fun s' _ k => ne s' fun hs => k r g (hs ▸ c)⟩
  · intro r' s' p' k
    by_cases hs : s = s'
    · subst hs
      obtain rfl := F.sep r r' s p' g c k
      obtain rfl : [] = p' := by simpa [c] using k
      simp [at', idx_set gone e, walk_nil]
    · simp only [at', ne s' hs]; exact F.root r' s' p' k
  · intro r' s' p' k q' t ht
    by_cases hs : s = s'
    · subst hs
      obtain rfl := F.sep r r' s p' g c k
      exact ⟨fun _ => ⟨[], by simp, List.nil_prefix⟩, fun _ => ⟨[], by simp, .inl List.nil_prefix⟩⟩
    · simp only [at', ne s' hs] at ht
      have := F.gaps r' s' p' k q' t ht
      exact ⟨fun z => let ⟨m, a, b⟩ := this.1 z; ⟨m, by simp [a], b⟩, fun z => let ⟨m, a, b⟩ := this.2 z; ⟨m, by simp [a], b⟩⟩
theorem Step.refl {own ρ M ts} (F : Frame own ρ M ts) : Step own ρ M ts ts := ⟨F, Same.refl ..⟩

theorem trees_give {own Γ ρ env M M' ts} (F : Frame own ρ M ts) (E : Env Γ ρ env) {a as}
    (h : checkArgs ⟨own, Γ⟩ M (a :: as) = some M') (g : a.gives) :
    ∃ M1, checkArgs ⟨own, Γ⟩ M1 as = some M' ∧ Safe (give trees env ts a) fun r => r.1.whole ∧ Step own ρ M1 ts r.2 := by
  cases a with
  | lend x => simp [Arg.gives] at g
  | word n => exact ⟨M, by simpa [checkArgs] using h, rfl, Step.refl F⟩
  | copy x =>
    simp only [checkArgs] at h
    split at h
    case isFalse => simp at h
    case isTrue c =>
    refine ⟨M, h, ?_⟩
    have := trees_copy F E c
    simp only [give]
    cases e : var env x <;> simp_all [safe_fault]
    exact this.bind fun k _ _ => ⟨rfl, Step.refl F⟩
  | move x =>
    simp only [checkArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨M1, a, b⟩ := h
    exact ⟨M1, b, trees_take F E a⟩

theorem trees_gives {own Γ ρ env M'} (E : Env Γ ρ env) : ∀ {as : List Arg} {M ts}, Frame own ρ M ts →
    checkArgs ⟨own, Γ⟩ M as = some M' → as.all Arg.gives →
    Safe (gives trees env ts as) fun r => (∀ t ∈ r.1, t.whole) ∧ Step own ρ M' ts r.2
  | [], M, ts, F, h, _ => by
    simp only [checkArgs, Option.some.injEq] at h
    subst h
    exact ⟨by simp, Step.refl F⟩
  | a :: as, M, ts, F, h, g => by
    simp only [List.all_cons, Bool.and_eq_true] at g
    obtain ⟨M1, h, s⟩ := trees_give F E h g.1
    refine s.bind fun ⟨v, ts1⟩ _ ⟨w, S⟩ => (trees_gives E S.frame h g.2).bind fun ⟨vs, ts2⟩ _ ⟨ws, T⟩ => ?_
    exact ⟨by simpa using ⟨w, ws⟩, T.frame, S.same.trans T.same⟩

theorem trees_reads {own Γ ρ env M ts} (F : Frame own ρ M ts) (E : Env Γ ρ env) :
    ∀ {xs : List Nat}, xs.all (checkRead ⟨own, Γ⟩ M) → Safe (reads trees env ts xs) fun _ => True
  | [], _ => trivial
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := trees_copy F E h.1
    simp only [reads]
    cases e : var env x <;> simp_all [safe_fault]
    exact this.bind fun _ _ _ => (trees_reads F E (by simpa using h.2)).bind fun _ _ _ => trivial

/-- What is known after the arguments are in place. -/
structure Passed (own : List Bool) (ρ env : List Path) (M : List Path) (as : List Arg) (ts : Tree) (ps : List Path) (ts' : Tree) : Prop where
  frame : Frame own ρ M ts'
  size : ts.size ≤ ts'.size
  same : ∀ s, s < ts.size → (∀ r : Nat, own[r]? = some true → ρ[r]? ≠ some (s, [])) → ts'.idx s = ts.idx s
  old : ∀ (r s : Nat) (p : List Nat), ρ[r]? = some (s, p) → s < ts.size
  len : ps.length = as.length
  given : ∀ (i : Nat) (a : Arg), as[i]? = some a → a.gives → ∃ s, ps[i]? = some (s, []) ∧ ts.size ≤ s ∧ s < ts'.size ∧
    ∃ t, ts'.idx s = ok t ∧ t.whole
  distinct : ∀ (i j s : Nat) (a b : Arg), as[i]? = some a → a.gives → as[j]? = some b → b.gives →
    ps[i]? = some (s, []) → ps[j]? = some (s, []) → i = j
  lent : ∀ (i x : Nat), as[i]? = some (.lend x) → ∃ p, env[x]? = some p ∧ ps[i]? = some p

theorem trees_pass {own Γ ρ env M'} (E : Env Γ ρ env) : ∀ {as : List Arg} {M ts}, Frame own ρ M ts →
    checkArgs ⟨own, Γ⟩ M as = some M' → Safe (pass trees env ts as) fun r => Passed own ρ env M' as ts r.1 r.2
  | [], M, ts, F, h => by
    simp only [checkArgs, Option.some.injEq] at h
    subst h
    exact ⟨F, Nat.le_refl _, fun _ _ _ => rfl, F.bound, rfl, by simp, by simp, by simp⟩
  | a :: as, M, ts, F, h => by
    by_cases g : a.gives
    · obtain ⟨M1, h, s⟩ := trees_give F E h g
      have key : pass trees env ts (a :: as) = (do
          let (v, s) ← give trees env ts a
          let (ps, s') ← pass trees env (trees.push s v) as
          ok ((trees.size s, []) :: ps, s')) := by cases a <;> first | rfl | simp [Arg.gives] at g
      rw [key]
      refine s.bind fun ⟨v, t1⟩ _ ⟨w, S⟩ => ?_
      refine (trees_pass E (S.frame.push v) h).bind fun ⟨ps, t2⟩ _ P => ?_
      replace S : Step own ρ M1 ts t1 := S
      have z : (t1.add v).size = t1.size + 1 := size_add v S.frame.list
      have z1 : t1.size = ts.size := S.same.1
      have zs := P.size
      simp only [trees] at P zs ⊢
      have here : t2.idx t1.size = ok v := by
        rw [P.same _ (by omega) fun r _ k => absurd (S.frame.bound r _ _ k) (by omega)]
        exact idx_add v S.frame.list
      have later : ∀ (j : Nat) (b : Arg), as[j]? = some b → b.gives → ps[j]? ≠ some (t1.size, []) := fun j b hj hb k => by
        obtain ⟨s, c, d, _⟩ := P.given j b hj hb
        rw [c] at k; simp at k; omega
      refine ⟨P.frame, by dsimp only; omega, fun s hs k => ?_, F.bound, by simp [P.len], ?_, ?_, ?_⟩
      all_goals dsimp only
      · rw [P.same s (by omega) k, idx_add_lt v (by omega)]; exact S.same.2 s hs k
      · rintro (_ | i) b hi hb
        · exact ⟨t1.size, by simp, by omega, by omega, v, here, w⟩
        · obtain ⟨s, c, d, e⟩ := P.given i b (by simpa using hi) hb
          exact ⟨s, by simpa using c, by omega, e⟩
      · rintro (_ | i) (_ | j) s b c hi hb hj hc ki kj
        · rfl
        · simp at ki hj kj; subst ki; exact absurd kj (later j c hj hc)
        · simp at kj hi ki; subst kj; exact absurd ki (later i b hi hb)
        · simp at hi hj ki kj; rw [P.distinct i j s b c hi hb hj hc ki kj]
      · rintro (_ | i) x hi
        · simp at hi; subst hi; simp [Arg.gives] at g
        · simpa using P.lent i x (by simpa using hi)
    · cases a with
      | word _ | copy _ | move _ => simp [Arg.gives] at g
      | lend x =>
      simp only [pass, var]
      cases e : env[x]? with
      | none => simp
      | some p =>
      simp only [ok_bind]
      refine (trees_pass (M' := M') E F (by simpa [checkArgs] using h)).bind fun ⟨ps, t2⟩ _ P => ?_
      refine ⟨P.frame, P.size, P.same, F.bound, by simp [P.len], ?_, ?_, ?_⟩
      · rintro (_ | i) b hi hb
        · simp at hi; subst hi; simp [Arg.gives] at hb
        · simpa using P.given i b (by simpa using hi) hb
      · rintro (_ | i) (_ | j) s b c hi hb hj hc ki kj
        · rfl
        · simp at hi; subst hi; simp [Arg.gives] at hb
        · simp at hj; subst hj; simp [Arg.gives] at hc
        · simp at hi hj ki kj; rw [P.distinct i j s b c hi hb hj hc ki kj]
      · rintro (_ | i) y hi
        · simp at hi; subst hi; exact ⟨p, e, by simp⟩
        · simpa using P.lent i y (by simpa using hi)

theorem trees_pops : ∀ (k n : Nat) {ts : Tree}, ts.isList → k ≤ ts.size →
    Safe (pops trees n k ts) fun t => t.isList ∧ t.size = ts.size - k ∧ ∀ s, s < ts.size - k → t.idx s = ts.idx s
  | 0, _, ts, l, _ => ⟨l, rfl, fun _ _ => rfl⟩
  | k + 1, n, ts, l, h => by
    have e : trees.pop n ts = ok ts.init := by cases ts <;> simp_all [trees, isList, size]
    simp only [pops, e, ok_bind]
    have z := size_init l
    refine (trees_pops k n (list_init l) (by omega)).imp fun t _ ⟨a, b, c⟩ => ⟨a, by omega, fun s hs => ?_⟩
    rw [c s (by omega), idx_init l (by omega)]

/-- The first frame of a function. -/
theorem enter {own Γ ρ env M as ts ps ts'} (E : Env Γ ρ env) (P : Passed own ρ env M as ts ps ts')
    (h : as.all (lends ⟨own, Γ⟩ M)) : Frame (as.map Arg.gives) ps [] ts' := by
  -- The caller knows each place that it lends, and that nothing is missing there.
  have lent : ∀ (i x : Nat), as[i]? = some (.lend x) → ∃ r s p q, ρ[r]? = some (s, p) ∧ ps[i]? = some (s, p ++ q) ∧ Owned.intact M (r, q) := by
    intro i x hi
    have := List.all_eq_true.1 h _ (List.mem_of_getElem? hi)
    simp only [lends, checkLend, Option.any_eq_true] at this
    obtain ⟨⟨r, q⟩, a, b⟩ := this
    obtain ⟨s, p, c, d⟩ := E x r q a
    obtain ⟨p', e, f⟩ := P.lent i x hi
    rw [d] at e; cases e
    exact ⟨r, s, p, q, c, f, b⟩
  have arg : ∀ (i : Nat) (u : Path), ps[i]? = some u → ∃ a, as[i]? = some a := fun i u k => by
    have := (List.getElem?_eq_some_iff.1 k).1
    exact ⟨as[i]'(by rw [← P.len]; exact this), by simp⟩
  have split : ∀ (i s : Nat) (p : List Nat), ps[i]? = some (s, p) →
      (as.map Arg.gives)[i]? = some true ∧ p = [] ∧ ts.size ≤ s ∧ s < ts'.size ∧ (∃ t, ts'.idx s = ok t ∧ t.whole) ∨
      ∃ r p' q, ρ[r]? = some (s, p') ∧ p = p' ++ q ∧ Owned.intact M (r, q) := by
    intro i s p k
    obtain ⟨a, ha⟩ := arg i _ k
    by_cases g : a.gives
    · obtain ⟨s', c, d⟩ := P.given i a ha g
      rw [c] at k; simp at k
      obtain ⟨rfl, rfl⟩ := k
      exact .inl ⟨by simp [ha, g], rfl, d⟩
    · cases a with
      | word _ | copy _ | move _ => simp [Arg.gives] at g
      | lend x =>
        obtain ⟨r, s', p', q, c, d, e⟩ := lent i x ha
        rw [d] at k; simp at k
        obtain ⟨rfl, rfl⟩ := k
        exact .inr ⟨r, p', q, c, rfl, e⟩
  have owner : ∀ i : Nat, (as.map Arg.gives)[i]? = some true → ∃ a, as[i]? = some a ∧ a.gives := fun i k => by
    simpa using k
  refine ⟨P.frame.list, by simp [P.len], fun i s p k => ?_, fun i s p k => ?_, fun i k => ?_, fun i j s p k a b => ?_, fun i s p k q t ht => ?_⟩
  · rcases split i s p k with ⟨_, _, _, a, _⟩ | ⟨r, p', q, a, _⟩
    · exact a
    · exact P.frame.bound r s p' a
  · rcases split i s p k with ⟨_, rfl, _, _, t, a, _⟩ | ⟨r, p', q, a, rfl, b⟩
    · simp [at', a, walk_nil]
    · intro z
      have := P.frame.present a (intact_present b)
      rw [z] at this; exact this
  · obtain ⟨a, b, c⟩ := owner i k
    obtain ⟨s, d, _⟩ := P.given i a b c
    exact ⟨s, d⟩
  · obtain ⟨u, hu, gu⟩ := owner i k
    obtain ⟨s', c, d, d', _⟩ := P.given i u hu gu
    rw [c] at a; simp at a; subst a
    obtain ⟨v, hv⟩ := arg j _ b
    rcases split j s' p b with ⟨gv, rfl, _⟩ | ⟨r, p', q, e, rfl, _⟩
    · obtain ⟨v, hv, gv⟩ := owner j gv
      exact P.distinct i j s' u v hu gu hv gv c b
    · have := P.old r s' p' e; omega
  · have w : t.whole = true := by
      rcases split i s p k with ⟨_, rfl, _, _, u, a, b⟩ | ⟨r, p', q', a, rfl, b⟩
      · simp only [List.nil_append, at', a, ok_bind] at ht
        exact whole_walk b ht
      · have := P.frame.intact a b
        rw [at_append] at ht
        obtain ⟨u, c, d⟩ := bind_ok ht
        rw [c] at this
        exact whole_walk this.2 d
    exact ⟨fun z => by subst z; simp [whole] at w, fun z => by simp [w] at z⟩

theorem Env.fields {Γ ρ env r q s p} (E : Env Γ ρ env) (c : ρ[r]? = some (s, p)) (n : Nat) :
    Env (fieldsOf (r, q) n ++ Γ) ρ (fieldsOf (s, p ++ q) n ++ env) := by
  intro x r' q' h
  have l1 : (fieldsOf (r, q) n).length = n := by simp [fieldsOf]
  have l2 : (fieldsOf (s, p ++ q) n).length = n := by simp [fieldsOf]
  by_cases hx : x < n
  · rw [List.getElem?_append_left (by omega)] at h ⊢
    simp [fieldsOf, hx] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s, p, c, rfl, rfl⟩
  · rw [List.getElem?_append_right (by omega)] at h ⊢
    rw [l1] at h; rw [l2]
    exact E _ _ _ h

theorem mem_join {A B : List Path} {m} : m ∈ join A B ↔ m ∈ A ∨ m ∈ B := by
  simp only [join, List.mem_append, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  by_cases h : m ∈ B <;> simp [h]

theorem checks_get {sig C M p} : ∀ {bs : Branches} {M' c j b}, checks sig C M p bs = some M' → bs.get c = some (j, b) →
    ∃ M1, check sig (C.fields p j) M b = some M1 ∧ ∀ m ∈ M1, m ∈ M'
  | .nil, _, _, _, _, _, h => by simp [Branches.get] at h
  | .cons n e r, M', c, j, b, h, g => by
    simp only [checks, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨A, a1, B, b1, rfl⟩ := h
    cases c with
    | zero => simp [Branches.get] at g; obtain ⟨rfl, rfl⟩ := g; exact ⟨A, a1, fun m hm => mem_join.2 (.inl hm)⟩
    | succ c =>
      obtain ⟨M1, c1, d1⟩ := checks_get b1 g
      exact ⟨M1, c1, fun m hm => mem_join.2 (.inr (d1 m hm))⟩

theorem Def.frame_env (own : List Bool) {ps : List Path} (h : ps.length = own.length) :
    Env ((List.range own.length).map (·, [])) ps ps := by
  intro x r q k
  simp only [List.getElem?_map, Option.map_eq_some_iff] at k
  obtain ⟨y, a, b⟩ := k
  obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.1 a
  simp at hx b
  obtain ⟨rfl, rfl⟩ := b
  exact ⟨ps[x].1, ps[x].2, by simp [h, hx], by simp [h, hx]⟩

/-- Code that the checker accepts uses no value after it was moved, and it returns a value without gaps. -/
theorem check_sound {P : Prog} (ok' : P.check = true) : ∀ (n : Nat) {e own Γ ρ env M M' ts},
    check P.sig ⟨own, Γ⟩ M e = some M' → Frame own ρ M ts → Env Γ ρ env →
    Safe (eval trees P n e env ts) fun r => r.1.whole ∧ Step own ρ M' ts r.2
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, e, own, Γ, ρ, env, M, M', ts, h, F, E => by
    cases e with
    | word k => simp only [check, Option.some.injEq] at h; subst h; exact ⟨rfl, Step.refl F⟩
    | fail | lost => trivial
    | copy x =>
      simp only [check] at h
      split at h <;> simp at h
      subst h
      rename_i c
      have := trees_copy F E c
      simp only [eval]
      cases e : var env x <;> simp_all
      exact this.bind fun _ _ _ => ⟨rfl, Step.refl F⟩
    | move x => exact trees_take F E (by simpa [check] using h)
    | clone x =>
      simp only [check] at h
      split at h <;> simp at h
      subst h
      rename_i c
      simp only [checkLend, Option.any_eq_true] at c
      obtain ⟨⟨r, q⟩, a, b⟩ := c
      obtain ⟨s, p, c, d⟩ := var_ok E a
      simp only [eval, d, ok_bind]
      exact (F.intact c b).bind fun t _ w => by simp only [w.2, if_true, safe_ok]; exact ⟨trivial, Step.refl F⟩
    | op k xs =>
      simp only [check] at h
      split at h <;> simp at h
      subst h
      rename_i c
      exact (trees_reads F E c).bind fun _ _ _ => ⟨rfl, Step.refl F⟩
    | con c as =>
      simp only [check] at h
      split at h
      case isFalse => simp at h
      case isTrue g =>
      exact (trees_gives E F h g).bind fun ⟨vs, t⟩ _ ⟨a, b⟩ => ⟨by simpa [trees, whole] using whole_list a, b⟩
    | alias x b =>
      simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r, q⟩, a, h⟩ := h
      obtain ⟨s, p, c, d⟩ := var_ok E a
      simp only [eval, d, ok_bind]
      refine check_sound ok' n h F ?_
      rintro (_ | y) r' q' k
      · simp at k; obtain ⟨rfl, rfl⟩ := k; exact ⟨s, p, c, rfl⟩
      · exact E y r' q' (by simpa using k)
    | free x b =>
      simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r, q⟩, a, h⟩ := h
      split at h
      case isFalse => simp at h
      case isTrue g =>
      obtain ⟨g, rfl⟩ := g
      obtain ⟨s, p, c, d⟩ := var_ok E a
      obtain ⟨s', c'⟩ := F.slot r g
      obtain ⟨rfl, rfl⟩ : s = s' ∧ p = [] := by simpa [c] using c'
      simp only [eval, d, ok_bind]
      refine (trees_wipe F n g c).bind fun t1 _ S => ?_
      exact (check_sound ok' n h S.frame E).imp fun t _ ⟨w, T⟩ => ⟨w, T.frame, S.same.trans T.same⟩
    | cases x lo bs =>
      simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r, q⟩, a, h⟩ := h
      split at h
      case isFalse => simp at h
      case isTrue g =>
      obtain ⟨s, p, c, d⟩ := var_ok E a
      simp only [eval, d, ok_bind]
      have look : Safe (trees.look ts (s, p ++ q)) fun _ => True :=
        (F.present c g).bind fun t _ ht => by cases t <;> simp_all [asCon]
      refine look.bind fun ⟨i, k⟩ _ _ => ?_
      dsimp only
      cases e : bs.from lo i with
      | none => trivial
      | some jb =>
      obtain ⟨j, b⟩ := jb
      dsimp only
      split
      case isFalse => trivial
      case isTrue hj =>
      subst hj
      obtain ⟨M1, u, v⟩ := checks_get h (Branches.from_get e).2
      refine (check_sound ok' n u F (E.fields c j)).imp fun t _ ⟨w, S⟩ => ⟨w, S.frame.mono fun m hm _ => v m hm, S.same⟩
    | own e b =>
      simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨M1, h1, M2, h2, rfl⟩ := h
      refine (check_sound ok' n h1 F E).bind fun ⟨v, t1⟩ _ ⟨w, S⟩ => ?_
      dsimp only at w S ⊢
      have L := S.frame.list
      have len := F.len
      have z : (t1.add v).size = t1.size + 1 := size_add v L
      have here : (t1.add v).idx t1.size = ok v := idx_add v L
      have inv : ∀ (r s : Nat) (p : List Nat), (ρ ++ [(t1.size, [])])[r]? = some (s, p) →
          (ρ[r]? = some (s, p) ∧ r < own.length ∧ s < t1.size) ∨ (r = own.length ∧ s = t1.size ∧ p = []) := by
        intro r s p k
        by_cases hr : r < own.length
        · rw [List.getElem?_append_left (by omega)] at k
          exact .inl ⟨k, hr, S.frame.bound r s p k⟩
        · have := (List.getElem?_eq_some_iff.1 k).1
          simp at this
          obtain rfl : r = own.length := by omega
          rw [List.getElem?_append_right (by omega)] at k
          simp [len] at k
          exact .inr ⟨rfl, k.1.symm, k.2⟩
      have old : ∀ r : Nat, r < own.length → (ρ ++ [(t1.size, [])])[r]? = ρ[r]? ∧ (own ++ [true])[r]? = own[r]? := fun r hr =>
        ⟨List.getElem?_append_left (by omega), List.getElem?_append_left hr⟩
      have new : (ρ ++ [(t1.size, ([] : List Nat))])[own.length]? = some (t1.size, []) := by
        rw [← len]; simp
      have F0 := S.frame.push v
      have F1 : Frame (own ++ [true]) (ρ ++ [(t1.size, [])]) M1 (t1.add v) := by
        refine ⟨F0.list, by simp [len], fun r s p k => ?_, fun r s p k => ?_, fun r k => ?_, fun r r' s p k a b => ?_, fun r s p k q t ht => ?_⟩
        · rcases inv r s p k with ⟨a, _, _⟩ | ⟨rfl, rfl, rfl⟩
          · exact F0.bound r s p a
          · omega
        · rcases inv r s p k with ⟨a, _, _⟩ | ⟨rfl, rfl, rfl⟩
          · exact F0.root r s p a
          · simp [at', here, walk_nil]
        · by_cases hr : r < own.length
          · rw [(old r hr).1]; exact F0.slot r ((old r hr).2 ▸ k)
          · have := (List.getElem?_eq_some_iff.1 k).1
            simp at this
            obtain rfl : r = own.length := by omega
            exact ⟨_, new⟩
        · rcases inv r s [] a with ⟨a, hr, _⟩ | ⟨hr, hs, _⟩ <;> rcases inv r' s p b with ⟨b, hr', _⟩ | ⟨hr', hs', _⟩
          · exact F0.sep r r' s p ((old r hr).2 ▸ k) a b
          · omega
          · omega
          · omega
        · rcases inv r s p k with ⟨a, _, _⟩ | ⟨rfl, rfl, rfl⟩
          · exact F0.gaps r s p a q t ht
          · simp only [List.nil_append, at', here, ok_bind] at ht
            have u := whole_walk w ht
            exact ⟨fun z => by subst z; simp [whole] at u, fun z => by simp [u] at z⟩
      have E1 : Env ((own.length, []) :: Γ) (ρ ++ [(t1.size, [])]) ((t1.size, []) :: env) := by
        rintro (_ | y) r' q' k
        · simp at k; obtain ⟨rfl, rfl⟩ := k; exact ⟨_, _, new, by simp⟩
        · obtain ⟨s, p, a, b⟩ := E y r' q' (by simpa using k)
          have := (List.getElem?_eq_some_iff.1 a).1
          exact ⟨s, p, by rw [(old r' (by omega)).1]; exact a, by simpa using b⟩
      refine (check_sound ok' n h2 F1 E1).bind fun ⟨r, t2⟩ _ ⟨w2, S2⟩ => ?_
      dsimp only at w2 S2 ⊢
      have z2 : t2.size = t1.size + 1 := S2.same.1.trans z
      have L2 := S2.frame.list
      have e : trees.pop n t2 = ok t2.init := by cases t2 <;> simp_all [trees, isList, size]
      rw [e, ok_bind]
      have zi := size_init L2
      have keep : ∀ s, s < t1.size → t2.init.idx s = t2.idx s := fun s hs => idx_init L2 (by omega)
      refine ⟨w2, ?_, by dsimp only; rw [← S.same.1]; omega, fun s hs k => ?_⟩
      · have G : Frame own ρ M2 t2 := by
          have G := S2.frame
          refine ⟨G.list, len, fun r s p k => ?_, fun r s p k => ?_, fun r k => S.frame.slot r k, fun r r' s p k a b => S.frame.sep r r' s p k a b, fun r s p k => ?_⟩
          all_goals
            have hr : r < own.length := len ▸ (List.getElem?_eq_some_iff.1 k).1
            have k' := (old r hr).1.trans k
          · exact G.bound r s p k'
          · exact G.root r s p k'
          · exact G.gaps r s p k'
        have G' : Frame own ρ (M2.filter fun m => m.1 < own.length) t2 := G.mono fun m hm hl => by simp [hm, hl]
        exact G'.transfer (list_init L2) fun r s p k => by
          have := S.frame.bound r s p k
          exact ⟨by dsimp only; omega, keep s this⟩
      · have hs1 : s < t1.size := S.same.1 ▸ hs
        rw [keep s hs1, S2.same.2 s (by omega) fun r a b => ?_, idx_add_lt v hs1]
        · exact S.same.2 s hs k
        · rcases inv r s [] b with ⟨b, hr, _⟩ | ⟨rfl, rfl, _⟩
          · exact k r ((old r hr).2 ▸ a) b
          · omega
    | call f as =>
      simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨M1, h1, h⟩ := h
      split at h
      case isFalse => simp at h
      case isTrue g =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [eval]
      cases e : P.defs[f]? with
      | none => trivial
      | some d =>
      dsimp only
      have flags : d.owned = as.map Arg.gives := by simpa [Prog.sig, e] using g.1
      have cd : d.check P.sig = true := List.all_eq_true.1 ok' d (List.mem_of_getElem? e)
      simp only [Def.check, Option.isSome_iff_exists] at cd
      obtain ⟨Md, cd⟩ := cd
      refine (trees_pass E F h1).bind fun ⟨ps, t1⟩ _ Q => ?_
      dsimp only at Q ⊢
      have Fc := enter E Q g.2
      rw [← flags] at Fc
      refine (check_sound ok' n cd Fc (Def.frame_env _ Fc.len)).bind fun ⟨r, t2⟩ _ ⟨w, S⟩ => ?_
      dsimp only at w S ⊢
      have z := S.same.1
      have zq := Q.size
      refine (trees_pops (t2.size - ts.size) n S.frame.list (by omega)).bind fun t3 _ ⟨l3, z3, i3⟩ => ?_
      have back : ∀ s, s < ts.size → t3.idx s = t1.idx s := fun s hs => by
        rw [i3 s (by omega)]
        refine S.same.2 s (by omega) fun r a b => ?_
        rw [flags] at a
        obtain ⟨u, hu, gu⟩ : ∃ a, as[r]? = some a ∧ a.gives := by simpa using a
        obtain ⟨s', c, d, _⟩ := Q.given r u hu gu
        rw [c] at b; simp at b; omega
      refine ⟨w, Q.frame.transfer l3 fun r s p k => ?_, by dsimp only; omega, fun s hs k => ?_⟩
      · have := Q.old r s p k
        exact ⟨by dsimp only; omega, back s this⟩
      · exact (back s hs).trans (Q.same s hs k)
end Tautic.Owned
