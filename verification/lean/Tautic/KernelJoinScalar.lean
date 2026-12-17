import Tautic.KernelJoin

namespace Tautic.Kernel.Join
open Term Positive

variable {r : Rules} {t u v x y z a b m f : Term} {xs ys ps fs : Terms}
  {h : Head} {k : Nat} {es cs ds : Edges} {bs : List Branch}

structure Coherent (r : Rules) : Prop where
  stable : Stable r
  intArgs : ∀ {op xs v}, r.computeZ op xs = some v → ∀ {ds}, ¬ EdgeRed r (xs.map plain) ds
  strArgs : ∀ {op xs v}, r.computeStr op xs = some v → ∀ {ds}, ¬ EdgeRed r (xs.map plain) ds
  agree : ∀ {x v}, r.computeStr .eq [x,x] = some v → v = ctor "Bool" "True"

def Reflexive (strings : StrOp → List Input → Option Output) :=
  ∀ x v, strings .eq [x,x] = some v → v.term = ctor "Bool" "True"

theorem literal {i} (p : readInput t = some i) : ¬ Step r t u := by
  intro q
  unfold readInput at p
  split at p
  · rcases q.nodeInv with a | ⟨_,_,b⟩
    · exact a.active trivial
    · cases b
  · rcases q.nodeInv with a | ⟨_,_,b⟩
    · exact a.active trivial
    · cases b
  · contradiction

theorem primitive_args {α : Type} {fn : α → List Input → Option Output} {op}
    (p : primitive fn op xs = some v) : ¬ EdgeRed r (xs.map plain) ds := by
  unfold primitive at p
  obtain ⟨o,c,rfl⟩ := Option.map_eq_some_iff.mp p
  obtain ⟨is_,e,_⟩ := Option.bind_eq_some_iff.mp c
  clear c p
  suffices ∀ (xs : Terms) is_, xs.mapM readInput = some is_ → ∀ ds, ¬ EdgeRed r (xs.map plain) ds from
    this xs is_ e ds
  intro ys
  induction ys with
  | nil => intro _ _ _ m; cases m
  | cons y ys ih =>
    intro args h _ m
    rw [List.mapM_cons] at h
    obtain ⟨i,u,b⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨js,t,_⟩ := Option.bind_eq_some_iff.mp b
    cases m with
    | head z => exact literal u z
    | tail z => exact ih js t _ z

theorem coherent {reg : Registry} {δ strings} (ok : Stable (reg.rules δ strings))
    (p : Reflexive strings) : Coherent (reg.rules δ strings) := by
  refine ⟨ok,fun h => primitive_args (fn := integer) h,fun h => primitive_args (fn := strings) h,?_⟩
  intro x v h
  change primitive strings .eq [x,x] = some v at h
  unfold primitive at h
  obtain ⟨o,g,rfl⟩ := Option.map_eq_some_iff.mp h
  cases e : readInput x with
  | none => simp [List.mapM_cons,e] at g
  | some a =>
    apply p a
    simpa [List.mapM_cons,e] using g

theorem ints {op} (q : Root r (intOp op xs) v) : r.computeZ op xs = some v := by
  rcases q.split with s | o
  · cases s
  · generalize e : intOp op xs = t at o
    cases o with
    | intR p =>
      simp only [intOp,node.injEq,Head.intOp.injEq] at e
      obtain ⟨rfl,eq⟩ := e
      rw [sameList (f := plain) (by intro _ _ k; exact congrArg Prod.snd k) eq]
      exact p
    | _ => cases e

theorem strs {op} (q : Root r (strOp op xs) v) :
    r.computeStr op xs = some v ∨
      ∃ x, op = .eq ∧ xs = [x,x] ∧ v = ctor "Bool" "True" := by
  rcases q.split with s | o
  · cases s
  · generalize e : strOp op xs = t at o
    cases o with
    | strR p =>
      simp only [strOp,node.injEq,Head.strOp.injEq] at e
      obtain ⟨rfl,eq⟩ := e
      rw [sameList (f := plain) (by intro _ _ k; exact congrArg Prod.snd k) eq]
      exact .inl p
    | strRefl x =>
      simp only [strOp,node.injEq,Head.strOp.injEq] at e
      exact .inr ⟨x,e.1,sameList (f := plain) (by intro _ _ k; exact congrArg Prod.snd k) e.2,rfl⟩
    | _ => cases e

theorem atInt {op} (c : Coherent r) (p : r.computeZ op xs = some u)
    (q : Step r (intOp op xs) v) : Common r u v := by
  rcases q.nodeInv with w | ⟨_,_,e⟩
  · have t := ints w; rw [p] at t; cases t; exact same
  · exact False.elim (c.intArgs p e)

theorem atStr {op} (c : Coherent r) (p : r.computeStr op xs = some u)
    (q : Step r (strOp op xs) v) : Common r u v := by
  rcases q.nodeInv with w | ⟨_,_,e⟩
  · rcases strs w with t | ⟨_,rfl,rfl,rfl⟩
    · rw [p] at t; cases t; exact same
    · rw [c.agree p]; exact same
  · exact False.elim (c.strArgs p e)

-- Reducing one copy in a duplicated argument disables reflexivity.
-- The other copy can take the same step before firing the rule.
theorem atRefl (c : Coherent r) (q : Step r (strOp .eq [x,x]) v) :
    Common r (ctor "Bool" "True") v := by
  rcases q.nodeInv with w | ⟨_,rfl,e⟩
  · rcases strs w with t | ⟨_,_,_,rfl⟩
    · rw [c.agree t]; exact same
    · exact same
  · cases e with
    | head s =>
      exact ⟨_,.refl,.tail (.tail .refl (.under _ [_] 0 [] s)) (.root (.strRefl _))⟩
    | tail e =>
      cases e with
      | head s =>
        exact ⟨_,.refl,.tail (.tail .refl (.under _ [] 0 [_] s)) (.root (.strRefl _))⟩
      | tail e => cases e

theorem atRoot (c : Coherent r) (p : Root r t u) (q : Step r t v) : Common r u v := by
  cases p with
  | beta => exact atBeta c.stable q
  | zeta => exact atZeta c.stable q
  | delta h => exact atDelta h q
  | iota a h => exact atMatch c.stable ⟨_,_,rfl,a,h⟩ q
  | fixR s x => exact atBlock c.stable (.single _ _ _) s x q
  | groupR d s x => exact atBlock c.stable (.many d) s x q
  | intR h => exact atInt c h q
  | strR h => exact atStr c h q
  | strRefl => exact atRefl c q


