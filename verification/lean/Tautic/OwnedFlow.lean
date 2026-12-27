import Tautic.OwnedHeap
/-! No code borrows a function that runs once and calls it.

A function value is a constructor that holds what the function keeps. The checker below follows where
each of them can go, and accepts `Exp.lost` only in branches for functions that cannot get there. -/
namespace Tautic.Owned
open Res Tree

/-- Which functions a value can be, by the constructors from `first` on. Constructors without fields are
words, which do not count. A function inside of a value belongs to the field that holds it. -/
structure Sets where
  first : Nat
  params : Nat → Nat → List Nat
  results : Nat → List Nat
  fields : Nat → Nat → List Nat

/-- Argument `i` fits into `S i`. -/
def fits (Γ : List (List Nat)) (S : Nat → List Nat) : Nat → List Arg → Bool
  | _, [] => true
  | i, .move x :: as | i, .lend x :: as => (Γ[x]?).any (·.all (S i).contains) && fits Γ S (i + 1) as
  | i, .word _ :: as | i, .copy _ :: as => fits Γ S (i + 1) as

/-- Values in `S` never get to the branch for `c`. -/
def Sets.skips (T : Sets) (S : List Nat) (c n : Nat) : Bool := decide (T.first ≤ c) && decide (0 < n) && !S.contains c
def Sets.inside (T : Sets) (c n : Nat) : List (List Nat) := (List.range n).map (T.fields c)

mutual
/-- The functions that the result can be. -/
def flow (T : Sets) (Γ : List (List Nat)) : Exp → Option (List Nat)
  | .word _ | .copy _ | .op _ _ | .fail => some []
  | .move x | .clone x => Γ[x]?
  | .con c as => if fits Γ (T.fields c) 0 as then some (if T.first ≤ c then [c] else []) else none
  | .own e b => do flow T ((← flow T Γ e) :: Γ) b
  | .alias x b => do flow T ((← Γ[x]?) :: Γ) b
  | .free _ b => flow T Γ b
  | .cases x lo bs => do flows T Γ (← Γ[x]?) lo bs
  | .call f as => if fits Γ (T.params f) 0 as then some (T.results f) else none
  | .lost => none
def flows (T : Sets) (Γ : List (List Nat)) (S : List Nat) : Nat → Branches → Option (List Nat)
  | _, .nil => some []
  | c, .cons n b r =>
    if T.skips S c n then flows T Γ S (c + 1) r
    else do some ((← flow T (T.inside c n ++ Γ) b) ++ (← flows T Γ S (c + 1) r))
end

def Sets.checkDef (T : Sets) (f : Nat) (d : Def) : Bool :=
  (flow T ((List.range d.owned.length).map (T.params f)) d.body).any (·.all (T.results f).contains)
def Sets.check (T : Sets) (P : Prog) : Bool := P.defs.zipIdx.all fun d => T.checkDef d.2 d.1

/-! ## Soundness -/

/-- `r` does not come from `Exp.lost`, and a result satisfies `Q`. -/
def Flows {α : Type} (r : Res α) (Q : α → Prop) : Prop :=
  match r with
  | ok a => Q a
  | lost => False
  | _ => True
@[simp] theorem flows_ok {α : Type} (a : α) (Q : α → Prop) : Flows (ok a) Q = Q a := rfl
theorem Flows.bind {α β : Type} {r : Res α} {f : α → Res β} {Q : α → Prop} {R : β → Prop}
    (h : Flows r Q) (g : ∀ a, r = ok a → Q a → Flows (f a) R) : Flows (r >>= f) R := by
  cases r <;> simp_all [Flows]
theorem Flows.imp {α : Type} {r : Res α} {Q R : α → Prop} (h : Flows r Q) (g : ∀ a, r = ok a → Q a → R a) : Flows r R := by
  cases r <;> simp_all [Flows]
theorem Flows.of {α : Type} {r : Res α} {Q : α → Prop} (h : r ≠ lost) (g : ∀ a, r = ok a → Q a) : Flows r Q := by
  cases r <;> simp_all [Flows]
theorem bind_lost {α β : Type} {r : Res α} {f : α → Res β} (h : r ≠ lost) (g : ∀ a, f a ≠ lost) : (r >>= f) ≠ lost := by
  cases r <;> simp_all

namespace Tree
theorem idx_not_lost : ∀ {t : Tree} {k}, t.idx k ≠ lost
  | cons _ _, 0 => by simp [idx]
  | cons _ t, k + 1 => by simpa [idx] using idx_not_lost (t := t) (k := k)
  | word _, _ | gone, _ | node _ _, _ | nil, _ => by simp [idx]
theorem walk_not_lost : ∀ {p : List Nat} {t : Tree}, t.walk p ≠ lost
  | [], t => by simp [walk_nil]
  | _ :: _, node _ _ => by simp only [walk]; exact bind_lost idx_not_lost fun _ => walk_not_lost
  | _ :: _, word _ | _ :: _, gone | _ :: _, nil | _ :: _, cons _ _ => by simp [walk]
theorem cut_not_lost : ∀ {p : List Nat} {t : Tree}, t.cut p ≠ lost
  | [], t => by cases t <;> simp [cut]
  | _ :: _, node _ _ => by
    simp only [cut]; exact bind_lost idx_not_lost fun _ => bind_lost cut_not_lost fun _ => by simp
  | _ :: _, word _ | _ :: _, gone | _ :: _, nil | _ :: _, cons _ _ => by simp [cut]
theorem at_not_lost {t : Tree} {p : Path} : t.at' p ≠ lost := bind_lost idx_not_lost fun _ => walk_not_lost
theorem idx_ofList : ∀ {vs : List Tree} {k u}, (ofList vs).idx k = ok u → vs[k]? = some u
  | [], _, _, h => by simp [ofList, idx] at h
  | v :: vs, 0, u, h => by simpa [ofList, idx] using h
  | v :: vs, k + 1, u, h => by simpa using idx_ofList (vs := vs) (by simpa [ofList, idx] using h)

/-- `t` has the constructors of `u`, but parts may be missing. -/
def Sub (t u : Tree) : Prop := ∀ q c fs, t.walk q = ok (node c fs) → ∃ gs, u.walk q = ok (node c gs)
theorem Sub.refl (t : Tree) : Sub t t := fun _ _ fs h => ⟨fs, h⟩
theorem Sub.trans {t u v : Tree} (h : Sub t u) (g : Sub u v) : Sub t v := fun q c fs k =>
  let ⟨_, k⟩ := h q c fs k; g q c _ k
theorem sub_gone (t : Tree) : Sub gone t := fun q _ _ h => by cases q <;> simp [walk] at h
theorem cut_sub : ∀ {p : List Nat} {t u t' : Tree}, t.cut p = ok (u, t') → Sub t' t
  | [], t, u, t', h => by
    have : t' = gone := by cases t <;> simp [cut] at h <;> exact h.2.symm
    exact this ▸ sub_gone t
  | k :: p, node c fs, u, t', h => by
    simp only [cut] at h
    obtain ⟨w, e1, h⟩ := bind_ok h
    obtain ⟨⟨u', w'⟩, e2, h⟩ := bind_ok h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    rintro (_ | ⟨j, q⟩) d gs hq
    · simp [walk] at hq; exact ⟨fs, by simp [walk, hq.1]⟩
    · by_cases hj : k = j
      · subst hj
        simp only [walk, idx_set w' e1, ok_bind] at hq
        simpa [walk, e1] using cut_sub e2 q d gs hq
      · simp only [walk, idx_set_ne _ _ _ _ hj] at hq
        exact ⟨gs, by simpa only [walk] using hq⟩
  | _ :: _, word _, _, _, h | _ :: _, gone, _, _, h | _ :: _, nil, _, _, h | _ :: _, cons _ _, _, _, h => by simp [cut] at h
end Tree

section
variable (T : Sets)
/-- If `t` is a function, it is one in `S`. -/
def Root (S : List Nat) (t : Tree) : Prop := ∀ c fs, t = node c fs → T.first ≤ c → c ∈ S
/-- The functions inside of `t` are where they may be. -/
def Inner (t : Tree) : Prop := ∀ q k c d fs gs, t.walk q = ok (node c fs) → t.walk (q ++ [k]) = ok (node d gs) →
  T.first ≤ d → d ∈ T.fields c k
def Stack (ts : Tree) : Prop := ts.isList ∧ ∀ s u, ts.idx s = ok u → Inner T u
/-- What the variables can be. -/
def Vars (Γ : List (List Nat)) (env : List Path) (ts : Tree) : Prop :=
  ∀ (x : Nat) (S : List Nat) (p : Path), Γ[x]? = some S → env[x]? = some p → p.1 < ts.size ∧ ∀ u, ts.at' p = ok u → Root T S u
end

/-- `ts'` has more slots than `ts`, and in the slots of `ts` nothing new. -/
def Later (ts ts' : Tree) : Prop :=
  ts.size ≤ ts'.size ∧ ∀ s u, s < ts.size → ts'.idx s = ok u → ∃ v, ts.idx s = ok v ∧ Sub u v
theorem Later.refl (ts : Tree) : Later ts ts := ⟨Nat.le_refl _, fun _ u _ h => ⟨u, h, Sub.refl u⟩⟩
theorem Later.trans {a b c : Tree} (h : Later a b) (g : Later b c) : Later a c :=
  ⟨Nat.le_trans h.1 g.1, fun s u l k =>
    let ⟨_, k, x⟩ := g.2 s u (Nat.lt_of_lt_of_le l h.1) k
    let ⟨w, k, y⟩ := h.2 s _ l k
    ⟨w, k, x.trans y⟩⟩
theorem Later.at {a b : Tree} (h : Later a b) {p : Path} (l : p.1 < a.size) {c fs} (k : b.at' p = ok (node c fs)) :
    ∃ gs, a.at' p = ok (node c gs) := by
  obtain ⟨u, e, k⟩ := bind_ok k
  obtain ⟨v, e', s⟩ := h.2 _ u l e
  obtain ⟨gs, k⟩ := s _ _ _ k
  exact ⟨gs, by simp [at', e', k]⟩

variable {T : Sets}

theorem Root.mono {S S' : List Nat} {t} (h : Root T S t) (g : ∀ c ∈ S, c ∈ S') : Root T S' t :=
  fun c fs e l => g c (h c fs e l)
theorem root_word (S n) : Root T S (word n) := fun _ _ h => by simp at h
theorem inner_word (n) : Inner T (word n) := fun q _ _ _ _ _ h => by cases q <;> simp [Tree.walk] at h
theorem Inner.walk {t u : Tree} {p} (h : Inner T t) (e : t.walk p = ok u) : Inner T u := fun q k c d fs gs a b =>
  h (p ++ q) k c d fs gs (by simp [walk_append, e, a]) (by rw [List.append_assoc, walk_append, e]; exact b)
theorem Inner.sub {t u : Tree} (h : Inner T u) (s : Sub t u) : Inner T t := fun q k c d _ _ a b l =>
  let ⟨_, a⟩ := s _ _ _ a; let ⟨_, b⟩ := s _ _ _ b; h q k c d _ _ a b l
theorem Stack.at {ts : Tree} (h : Stack T ts) {p : Path} {u} (e : ts.at' p = ok u) : Inner T u :=
  let ⟨w, a, b⟩ := bind_ok e; (h.2 _ w a).walk b
theorem Vars.later {Γ env a b} (h : Vars T Γ env a) (g : Later a b) : Vars T Γ env b := fun x S p i j =>
  let ⟨l, k⟩ := h x S p i j
  ⟨Nat.lt_of_lt_of_le l g.1, fun u e c fs z m => by
    subst z
    obtain ⟨gs, e⟩ := g.at l e
    exact k _ e c gs rfl m⟩
theorem Vars.cons {Γ env ts S p} (h : Vars T Γ env ts) (l : p.1 < ts.size) (k : ∀ u, ts.at' p = ok u → Root T S u) :
    Vars T (S :: Γ) (p :: env) ts := by
  rintro (_ | x) S' p' i j
  · simp at i j; subst i j; exact ⟨l, k⟩
  · exact h x S' p' (by simpa using i) (by simpa using j)

theorem stack_push {ts v} (h : Stack T ts) (i : Inner T v) : Stack T (ts.add v) ∧ Later ts (ts.add v) := by
  refine ⟨⟨list_add v h.1, fun s u e => ?_⟩, by rw [size_add v h.1]; omega, fun s u l e => ⟨u, by rwa [idx_add_lt v l] at e, Sub.refl u⟩⟩
  have l := idx_lt e
  rw [size_add v h.1] at l
  by_cases hs : s < ts.size
  · rw [idx_add_lt v hs] at e; exact h.2 s u e
  · obtain rfl : s = ts.size := by omega
    rw [idx_add v h.1] at e; simp at e; exact e ▸ i
theorem stack_set {ts w w' s} (h : Stack T ts) (e : ts.idx s = ok w) (g : Sub w' w) :
    Stack T (ts.set s w') ∧ Later ts (ts.set s w') := by
  have new : ∀ j u, (ts.set s w').idx j = ok u → ∃ v, ts.idx j = ok v ∧ Sub u v := fun j u k => by
    by_cases hs : s = j
    · subst hs; rw [idx_set w' e] at k; simp at k; exact ⟨w, e, k ▸ g⟩
    · rw [idx_set_ne _ _ _ _ hs] at k; exact ⟨u, k, Sub.refl u⟩
  exact ⟨⟨list_set _ _ h.1, fun j u k => let ⟨v, a, b⟩ := new j u k; (h.2 j v a).sub b⟩,
    by rw [size_set]; exact Nat.le_refl _, fun j u _ k => new j u k⟩

/-- A step that leaves the number of slots as it is. -/
def Kept (T : Sets) (ts ts' : Tree) : Prop := Stack T ts' ∧ Later ts ts' ∧ ts'.size = ts.size
theorem Kept.refl {ts} (h : Stack T ts) : Kept T ts ts := ⟨h, Later.refl ts, rfl⟩
theorem Kept.trans {a b c} (h : Kept T a b) (g : Kept T b c) : Kept T a c := ⟨g.1, h.2.1.trans g.2.1, g.2.2.trans h.2.2⟩

theorem flow_var {Γ env ts x S} (V : Vars T Γ env ts) (h : Γ[x]? = some S) :
    Flows (var env x) fun p => p.1 < ts.size ∧ ∀ u, ts.at' p = ok u → Root T S u := by
  simp only [var]
  cases e : env[x]? with
  | none => trivial
  | some p => exact V x S p h e
theorem flow_copy {ts : Tree} {p : Path} : Flows (trees.copy ts p) fun _ => True :=
  Flows.of (bind_lost at_not_lost fun t => by cases t <;> simp [asWord]) fun _ _ => trivial
theorem var_not_lost {env x} : var env x ≠ lost := by simp only [var]; cases env[x]? <;> simp
theorem flow_take {ts S p} (I : Stack T ts) (R : ∀ u, ts.at' p = ok u → Root T S u) :
    Flows (trees.take ts p) fun r => Inner T r.1 ∧ Root T S r.1 ∧ Kept T ts r.2 := by
  refine Flows.of (bind_lost idx_not_lost fun _ => bind_lost cut_not_lost fun _ => by simp) fun r h => ?_
  obtain ⟨w, e1, h⟩ := bind_ok h
  obtain ⟨⟨u, w'⟩, e2, h⟩ := bind_ok h
  simp at h; subst h
  have e : ts.at' p = ok u := by simp [at', e1, (cut_spec e2).1]
  have ⟨a, b⟩ := stack_set I e1 (cut_sub e2)
  exact ⟨I.at e, R u e, a, b, size_set _ _ _⟩

theorem flow_give {Γ env ts a as i} {S : Nat → List Nat} (I : Stack T ts) (V : Vars T Γ env ts) (h : fits Γ S i (a :: as)) :
    fits Γ S (i + 1) as ∧ (a.gives → Flows (give trees env ts a) fun r => Inner T r.1 ∧ Root T (S i) r.1 ∧ Kept T ts r.2) := by
  cases a with
  | word n => exact ⟨h, fun _ => ⟨inner_word n, root_word _ n, Kept.refl I⟩⟩
  | copy x =>
    refine ⟨h, fun _ => ?_⟩
    exact (Flows.of (Q := fun _ => True) var_not_lost fun _ _ => trivial).bind fun p _ _ =>
      flow_copy.bind fun k _ _ => ⟨inner_word k, root_word _ k, Kept.refl I⟩
  | lend x =>
    simp only [fits, Bool.and_eq_true] at h
    exact ⟨h.2, fun g => by simp [Arg.gives] at g⟩
  | move x =>
    simp only [fits, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨S', e, k⟩, h⟩ := h
    exact ⟨h, fun _ => (flow_var V e).bind fun p _ ⟨_, R⟩ => flow_take I fun u z => (R u z).mono k⟩

theorem flow_gives {Γ env} {S : Nat → List Nat} : ∀ {as : List Arg} {i ts}, Stack T ts → Vars T Γ env ts → fits Γ S i as →
    Flows (gives trees env ts as) fun r => (∀ (k : Nat) v, r.1[k]? = some v → Inner T v ∧ Root T (S (i + k)) v) ∧ Kept T ts r.2
  | [], _, _, I, _, _ => ⟨by simp, Kept.refl I⟩
  | a :: as, i, ts, I, V, h => by
    obtain ⟨h1, h2⟩ := flow_give I V h
    simp only [gives]
    by_cases g : a.gives
    · refine (h2 g).bind fun ⟨v, t1⟩ _ ⟨a1, a2, K⟩ => ?_
      refine (flow_gives K.1 (V.later K.2.1) h1).bind fun ⟨vs, t2⟩ _ ⟨b, L⟩ => ⟨?_, K.trans L⟩
      rintro (_ | k) w e
      · simp at e; subst e; exact ⟨a1, a2⟩
      · have := b k w (by simpa using e)
        rwa [show i + (k + 1) = i + 1 + k by omega]
    · cases a <;> simp [Arg.gives] at g
      trivial

theorem flow_pass {Γ env} {S : Nat → List Nat} : ∀ {as : List Arg} {i ts}, Stack T ts → Vars T Γ env ts → fits Γ S i as →
    Flows (pass trees env ts as) fun r => Stack T r.2 ∧ Later ts r.2 ∧
      ∀ (k : Nat) p, r.1[k]? = some p → p.1 < r.2.size ∧ ∀ u, r.2.at' p = ok u → Root T (S (i + k)) u
  | [], _, ts, I, _, _ => ⟨I, Later.refl ts, by simp⟩
  | a :: as, i, ts, I, V, h => by
    obtain ⟨h1, h2⟩ := flow_give I V h
    by_cases g : a.gives
    · have go : Flows (give trees env ts a >>= fun r => pass trees env (trees.push r.2 r.1) as >>= fun q =>
          ok ((trees.size r.2, []) :: q.1, q.2)) fun r => Stack T r.2 ∧ Later ts r.2 ∧
            ∀ (k : Nat) p, r.1[k]? = some p → p.1 < r.2.size ∧ ∀ u, r.2.at' p = ok u → Root T (S (i + k)) u := by
        refine (h2 g).bind fun ⟨v, t1⟩ _ ⟨a1, a2, K⟩ => ?_
        dsimp only at a1 a2 K ⊢
        have ⟨I2, L2⟩ := stack_push K.1 a1
        have L := K.2.1.trans L2
        refine (flow_pass I2 (V.later L) h1).bind fun ⟨ps, t2⟩ _ ⟨J, M, b⟩ => ⟨J, L.trans M, ?_⟩
        rintro (_ | k) p e
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at e
          subst e
          have l : t1.size < (t1.add v).size := by rw [size_add v K.1.1]; omega
          refine ⟨Nat.lt_of_lt_of_le l M.1, fun u z c fs y m => ?_⟩
          subst y
          obtain ⟨gs, z⟩ := M.at (p := (t1.size, [])) l z
          simp only [at', idx_add v K.1.1, ok_bind, walk_nil, ok.injEq] at z
          exact a2 c gs z m
        · have := b k p (by simpa using e)
          rwa [show i + (k + 1) = i + 1 + k by omega]
      cases a with
      | lend x => simp [Arg.gives] at g
      | _ => exact go
    · cases a <;> simp [Arg.gives] at g
      rename_i x
      simp only [fits, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨S', e, k⟩, h⟩ := h
      simp only [pass]
      refine (flow_var V e).bind fun p _ ⟨l, R⟩ => ?_
      refine (flow_pass I V h).bind fun ⟨ps, t2⟩ _ ⟨J, M, b⟩ => ⟨J, M, ?_⟩
      rintro (_ | j) p' e'
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at e'
        subst e'
        refine ⟨Nat.lt_of_lt_of_le l M.1, fun u z c fs y m => ?_⟩
        subst y
        obtain ⟨gs, z⟩ := M.at l z
        exact k _ (R _ z c gs rfl m)
      · have := b j p' (by simpa using e')
        rwa [show i + (j + 1) = i + 1 + j by omega]

theorem reads_not_lost {env ts} : ∀ xs, reads trees env ts xs ≠ lost
  | [] => by simp [reads]
  | _ :: xs => by
    simp only [reads]
    exact bind_lost var_not_lost fun _ => bind_lost (fun h => by have := flow_copy (ts := ts) (p := ‹Path›); rw [h] at this; exact this)
      fun _ => bind_lost (reads_not_lost xs) fun _ => by simp

theorem flow_pops : ∀ (k n : Nat) {ts : Tree}, ts.isList → k ≤ ts.size →
    Flows (pops trees n k ts) fun t => t.isList ∧ t.size = ts.size - k ∧ ∀ s, s < ts.size - k → t.idx s = ts.idx s
  | 0, _, ts, l, _ => ⟨l, rfl, fun _ _ => rfl⟩
  | k + 1, n, ts, l, h => by
    have e : trees.pop n ts = ok ts.init := by cases ts <;> simp_all [trees, isList, size]
    simp only [pops, e, ok_bind]
    have z := size_init l
    refine (flow_pops k n (list_init l) (by omega)).imp fun t _ ⟨a, b, c⟩ => ⟨a, by omega, fun s hs => ?_⟩
    rw [c s (by omega), idx_init l (by omega)]

theorem flows_get {Γ S} : ∀ {bs : Branches} {lo R i j b}, flows T Γ S lo bs = some R → bs.get i = some (j, b) →
    T.skips S (lo + i) j = false → ∃ R', flow T (T.inside (lo + i) j ++ Γ) b = some R' ∧ ∀ c ∈ R', c ∈ R
  | .nil, _, _, _, _, _, _, h, _ => by simp [Branches.get] at h
  | .cons n b r, lo, R, i, j, b', h, g, k => by
    simp only [flows] at h
    cases i with
    | zero =>
      simp only [Branches.get, Option.some.injEq, Prod.mk.injEq] at g
      obtain ⟨rfl, rfl⟩ := g
      simp only [Nat.add_zero] at k ⊢
      simp only [k, Bool.false_eq_true, if_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨A, a, B, _, rfl⟩ := h
      exact ⟨A, a, fun c hc => by simp [hc]⟩
    | succ i =>
      have z : lo + (i + 1) = lo + 1 + i := by omega
      rw [z] at k ⊢
      split at h
      · exact flows_get h g k
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨A, _, B, b, rfl⟩ := h
        obtain ⟨R', x, y⟩ := flows_get b g k
        exact ⟨R', x, fun c hc => by simp [y c hc]⟩

theorem flow_sound {P : Prog} (ok' : T.check P = true) : ∀ (n : Nat) {e Γ env ts S},
    flow T Γ e = some S → Stack T ts → Vars T Γ env ts →
    Flows (eval trees P n e env ts) fun r => Inner T r.1 ∧ Root T S r.1 ∧ Kept T ts r.2
  | 0, _, _, _, _, _, _, _, _ => trivial
  | n + 1, e, Γ, env, ts, S, h, I, V => by
    cases e with
    | word k => exact ⟨inner_word k, root_word _ k, Kept.refl I⟩
    | fail => trivial
    | lost => simp [flow] at h
    | copy x =>
      exact (Flows.of (Q := fun _ => True) var_not_lost fun _ _ => trivial).bind fun p _ _ =>
        flow_copy.bind fun k _ _ => ⟨inner_word k, root_word _ k, Kept.refl I⟩
    | op k xs =>
      exact (Flows.of (Q := fun _ => True) (reads_not_lost xs) fun _ _ => trivial).bind fun ks _ _ =>
        ⟨inner_word _, root_word _ _, Kept.refl I⟩
    | move x => exact (flow_var V (S := S) (by simpa [flow] using h)).bind fun p _ ⟨_, R⟩ => flow_take I R
    | clone x =>
      refine (flow_var V (S := S) (by simpa [flow] using h)).bind fun p _ ⟨_, R⟩ => ?_
      refine (Flows.of (Q := fun t => ts.at' p = ok t) at_not_lost fun _ k => k).bind fun t _ k => ?_
      dsimp only
      split
      · exact ⟨I.at k, R t k, Kept.refl I⟩
      · trivial
    | con c as =>
      simp only [flow] at h
      split at h
      case isFalse => simp at h
      case isTrue g =>
      simp only [Option.some.injEq] at h
      subst h
      refine (flow_gives I V g).bind fun ⟨vs, t⟩ _ ⟨a, K⟩ => ⟨?_, ?_, K⟩
      · rintro (_ | ⟨j, q⟩) k c' d fs gs x y l
        · simp only [trees, walk_nil, ok.injEq, node.injEq] at x
          obtain ⟨rfl, rfl⟩ := x
          simp only [trees, List.nil_append, Tree.walk] at y
          obtain ⟨w, y, z⟩ := bind_ok y
          simp only [ok.injEq] at z
          simpa using (a k w (idx_ofList y)).2 d gs z l
        · simp only [trees, Tree.walk] at x
          obtain ⟨w, x, z⟩ := bind_ok x
          simp only [trees, List.cons_append, Tree.walk, x, ok_bind] at y
          exact (a j w (idx_ofList x)).1 q k c' d fs gs z y l
      · intro c' fs x l
        simp only [trees, node.injEq] at x
        obtain ⟨rfl, _⟩ := x
        simp [l]
    | alias x b =>
      simp only [flow, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨S', a, h⟩ := h
      exact (flow_var V a).bind fun p _ ⟨l, R⟩ => flow_sound ok' n h I (V.cons l R)
    | free x b =>
      refine (Flows.of (Q := fun _ => True) var_not_lost fun _ _ => trivial).bind fun p _ _ => ?_
      refine (Flows.of (r := trees.wipe n ts p.1) (Q := Kept T ts) (bind_lost idx_not_lost fun _ => by simp) fun t k => ?_).bind fun t _ K => ?_
      · obtain ⟨w, e, k⟩ := bind_ok k
        simp at k; subst k
        have ⟨a, b⟩ := stack_set I e (sub_gone w)
        exact ⟨a, b, size_set _ _ _⟩
      · exact (flow_sound ok' n (by simpa [flow] using h) K.1 (V.later K.2.1)).imp fun _ _ ⟨a, b, L⟩ => ⟨a, b, K.trans L⟩
    | own e b =>
      simp only [flow, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨S', a, h⟩ := h
      refine (flow_sound ok' n a I V).bind fun ⟨v, t1⟩ _ ⟨i, R, K⟩ => ?_
      dsimp only at i R K ⊢
      have ⟨I2, L2⟩ := stack_push K.1 i
      have z := size_add v K.1.1
      have V2 : Vars T (S' :: Γ) ((t1.size, []) :: env) (t1.add v) := (V.later (K.2.1.trans L2)).cons (by dsimp only; omega) fun u k => by
        simp only [at', idx_add v K.1.1, ok_bind, walk_nil, ok.injEq] at k
        exact k ▸ R
      refine (flow_sound ok' n h I2 V2).bind fun ⟨r, t2⟩ _ ⟨i', R', K'⟩ => ?_
      dsimp only at i' R' K' ⊢
      have z' : t2.size = t1.size + 1 := K'.2.2.trans z
      have l := K'.1.1
      have e : trees.pop n t2 = ok t2.init := by cases t2 <;> simp_all [trees, isList, size]
      have zi := size_init l
      rw [e, ok_bind]
      have L : Later t1 t2.init := ⟨by omega, fun s u hs k => by
        rw [idx_init l (by omega)] at k
        exact (L2.trans K'.2.1).2 s u hs k⟩
      refine ⟨i', R', ⟨list_init l, fun s u k => ?_⟩, K.2.1.trans L, by dsimp only; rw [← K.2.2]; omega⟩
      dsimp only at k
      have hs := idx_lt k
      rw [idx_init l (by omega)] at k
      exact K'.1.2 s u k
    | cases x lo bs =>
      simp only [flow, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨S', a, h⟩ := h
      refine (flow_var V a).bind fun p _ ⟨l, R⟩ => ?_
      refine (Flows.of (r := trees.look ts p) (Q := fun r => r.2 = 0 ∨ ∃ fs, ts.at' p = ok (node r.1 fs) ∧ fs.size = r.2)
        (bind_lost at_not_lost fun t => by cases t <;> simp [asCon]) fun r k => ?_).bind fun ⟨c, k⟩ _ Q => ?_
      · obtain ⟨t, e, k⟩ := bind_ok k
        cases t <;> simp [asCon] at k <;> subst k
        · exact .inl rfl
        · exact .inr ⟨_, e, rfl⟩
      dsimp only at Q ⊢
      cases e : bs.from lo c with
      | none => trivial
      | some jb =>
      obtain ⟨j, b⟩ := jb
      dsimp only
      split
      case isFalse => trivial
      case isTrue hj =>
      subst hj
      obtain ⟨hl, g⟩ := Branches.from_get e
      have z : lo + (c - lo) = c := by omega
      have sk : T.skips S' (lo + (c - lo)) j = false := by
        rw [z]
        rcases Q with rfl | ⟨fs, q, _⟩
        · simp [Sets.skips]
        · by_cases m : T.first ≤ c
          · simp [Sets.skips, R _ q c fs rfl m]
          · simp [Sets.skips, m]
      obtain ⟨R', u, w⟩ := flows_get h g sk
      rw [z] at u
      refine (flow_sound ok' n u I ?_).imp fun t _ ⟨a, b, K⟩ => ⟨a, b.mono w, K⟩
      intro y S'' p' i1 i2
      by_cases hy : y < j
      · rw [List.getElem?_append_left (by simp [Sets.inside, hy])] at i1
        rw [List.getElem?_append_left (by simp [fieldsOf, hy])] at i2
        simp [Sets.inside, hy] at i1
        simp [fieldsOf, hy] at i2
        subst i1 i2
        refine ⟨l, fun u hu d gs hd m => ?_⟩
        subst hd
        rcases Q with rfl | ⟨fs, q, _⟩
        · omega
        · obtain ⟨w, q1, q2⟩ := bind_ok q
          simp only [at', q1, ok_bind] at hu
          exact I.2 _ w q1 p.2 y c d fs gs q2 hu m
      · rw [List.getElem?_append_right (by simp [Sets.inside]; omega)] at i1
        rw [List.getElem?_append_right (by simp [fieldsOf]; omega)] at i2
        simp only [Sets.inside, fieldsOf, List.length_map, List.length_range] at i1 i2
        exact V _ _ _ i1 i2
    | call f as =>
      simp only [flow] at h
      split at h
      case isFalse => simp at h
      case isTrue g =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [eval]
      cases hd : P.defs[f]? with
      | none => trivial
      | some d =>
      have good : T.checkDef f d := by
        have := List.all_eq_true.1 ok' (d, f) (by rw [List.mem_zipIdx_iff_getElem?]; exact hd)
        exact this
      simp only [Sets.checkDef, Option.any_eq_true, List.all_eq_true, List.contains_iff_mem] at good
      obtain ⟨R', c1, c2⟩ := good
      refine (flow_pass I V g).bind fun ⟨ps, t1⟩ _ ⟨J, M, b⟩ => ?_
      dsimp only at J M b ⊢
      have V1 : Vars T ((List.range d.owned.length).map (T.params f)) ps t1 := fun x S p i1 i2 => by
        have hx : x < d.owned.length := by have := (List.getElem?_eq_some_iff.1 i1).1; simpa using this
        simp [hx] at i1
        subst i1
        simpa using b x p i2
      refine (flow_sound ok' n c1 J V1).bind fun ⟨r, t2⟩ _ ⟨i, R, K⟩ => ?_
      dsimp only at i R K ⊢
      have z := K.2.2
      have m := M.1
      refine (flow_pops (trees.size t2 - trees.size ts) n K.1.1 (Nat.sub_le _ _)).bind fun t3 _ ⟨a1, a2, a3⟩ => ?_
      have z3 : t3.size = ts.size := by simp only [trees] at a2; omega
      have old : ∀ s, s < ts.size → t3.idx s = t2.idx s := fun s hs => a3 s (by simp only [trees]; omega)
      refine ⟨i, R.mono c2, ⟨a1, fun s u k => ?_⟩, ⟨by dsimp only; omega, fun s u hs k => ?_⟩, z3⟩
      · dsimp only at k
        have hs := idx_lt k
        rw [old s (by omega)] at k
        exact K.1.2 s u k
      · rw [old s hs] at k
        exact (M.trans K.2.1).2 s u hs k

/-- A program that both checkers accept never borrows a function that runs once and calls it, also in the heap. -/
theorem never_lost {P : Prog} (h : P.check = true) (g : T.check P = true) (n f : Nat) (e : P.sig[f]? = some []) :
    eval heap P n (.call f []) [] .empty ≠ lost := by
  have F : Frame [] [] [] nil := ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩
  have S := check_sound h n (e := .call f []) (own := []) (Γ := []) (ρ := []) (env := []) (M := []) (M' := []) (ts := nil)
    (by simp [check, checkArgs, e]) F (by intro x r q k; simp at k)
  have W := flow_sound g n (e := .call f []) (Γ := []) (env := []) (ts := nil) (S := T.results f)
    (by simp [flow, fits]) ⟨rfl, fun s u k => by simp [Tree.idx] at k⟩ (fun x _ _ k => by simp at k)
  have U := eval_sim P n (.call f []) [] (s := .empty) (us := nil) (vs := []) (ts := nil)
    ⟨rfl, rfl, fun _ _ => rfl, [], [], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp, by simp [Heap.empty]⟩
  intro z
  rw [z] at U
  cases q : eval trees P n (.call f []) [] nil <;> simp_all [Sim, Safe, Flows]

/-! ## Examples -/

/-- Function 0 calls the function that it borrows. Constructor 1 is a function that runs once. -/
def lender (once : Bool) : Prog :=
  ⟨[⟨[false], .cases 0 1 (.cons 1 .lost (.cons 1 (.word 7) .nil))⟩,
    ⟨[], .own (.con (if once then 1 else 2) [.word 5]) (.call 0 [.lend 0])⟩], fun _ _ => 0⟩
def lent (once : Bool) : Sets := ⟨1, fun _ _ => [if once then 1 else 2], fun _ => [], fun _ _ => []⟩
example : (lender true).check ∧ (lent true).check (lender true) = false := by decide +kernel
example : (lender false).check ∧ (lent false).check (lender false) := by decide +kernel
/-- The program that only the second checker rejects does make the call. -/
example : (match eval heap (lender true) 20 (.call 1 []) [] .empty with | .lost => true | _ => false) = true := by
  decide +kernel
end Tautic.Owned
