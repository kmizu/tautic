import Tautic.Opening
namespace Tautic.Dependent.NbE.Closure
open Tm

-- Scala value representation on the shared core. The outer application
-- constructor represents a neutral spine extended by one EApp.
inductive Runtime where
  | universe (s : SortK)
  | level (l : Nat)
  | app (f x : Runtime)
  | lam (a : Runtime) (body : Tm) (captured : List Runtime)
  | pi (a : Runtime) (body : Tm) (captured : List Runtime)

def inScope (k : Nat) : Tm → Prop
  | .sort _ => True
  | .var i => i < k
  | .app f x => inScope k f ∧ inScope k x
  | .lam a b | .pi a b => inScope k a ∧ inScope (k+1) b

def scala : Nat → List Runtime → Tm → Option Runtime
  | 0, _, _ => none
  | _+1, _, .sort s => some (.universe s)
  | _+1, e, .var i => e[i]?
  | n+1, e, .lam a b => (scala n e a).map (fun v => .lam v b e)
  | n+1, e, .pi a b => (scala n e a).map (fun v => .pi v b e)
  | n+1, e, .app f x => do
    let v ← scala n e f
    let u ← scala n e x
    match v with
    | .lam _ b c => scala n (u :: c) b
    | .level _ | .app .. => return .app v u
    | _ => none

def functionHead : Runtime → Bool
  | .lam .. => true
  | _ => false

inductive Rel (d : Nat) : Runtime → Val → Prop where
  | universe (s) : Rel d (.universe s) (.universe s)
  | level {l} : l < d → Rel d (.level l) (.free (d-l-1))
  | app {f g x y} : functionHead f = false → Rel d f g → Rel d x y → Rel d (.app f x) (.spine g y)
  | lam {a v b} {c : List Runtime} {e : Env} : Rel d a v → inScope (c.length+1) b →
      (∀ i (h : i < c.length), Rel d c[i] (e i)) → Rel d (.lam a b c) (.fn v b e)
  | pi {a v b} {c : List Runtime} {e : Env} : Rel d a v → inScope (c.length+1) b →
      (∀ i (h : i < c.length), Rel d c[i] (e i)) → Rel d (.pi a b c) (.prod v b e)

def Related (d : Nat) (c : List Runtime) (e : Env) :=
  ∀ i (h : i < c.length), Rel d c[i] (e i)

theorem Rel.weaken {d v w} (r : Rel d v w) : Rel (d+1) v (shift w) := by
  induction r with
  | «universe» => constructor
  | @level l h =>
    rw [shift, show d-l-1+1 = d+1-l-1 by omega]; exact .level (by omega)
  | app h _ _ i j => exact .app h i j
  | lam _ h _ i j => exact .lam i h j
  | pi _ h _ i j => exact .pi i h j

theorem Related.cons {d c e x y} (h : Related d c e) (r : Rel d x y) :
    Related d (x :: c) (push y e) := by
  intro i hi
  cases i with
  | zero => exact r
  | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)

theorem Related.openOne {d c e} (h : Related d c e) :
    Related (d+1) (.level d :: c) (fresh e) := by
  have w : Related (d+1) c (shift ∘ e) := fun i hi => (h i hi).weaken
  have r : Rel (d+1) (.level d) (.free 0) := by
    simpa using (Rel.level (l := d) (d := d+1) (by omega))
  exact w.cons r

def opened (c : List Runtime) (d k : Nat) :=
  (List.range k).foldl (fun env i => Runtime.level (d+i) :: env) c

theorem Related.openMany {d c e} (h : Related d c e) (k : Nat) :
    Related (d+k) (opened c d k) (Opening.extend k e) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have step : opened c d (k+1) = .level (d+k) :: opened c d k := by
      simp [opened, List.range_succ]
    rw [step]; exact ih.openOne

-- Simultaneous success/failure, plus a value relation on success.
inductive Agree (d : Nat) {t : Tm} : Option Runtime → Option (Result t) → Prop where
  | fail : Agree d none none
  | ok {v w} : Rel d v w.val → Agree d (some v) (some w)

theorem evaluation {d c e} (h : Related d c e) (n : Nat) (t : Tm) (ht : inScope c.length t) :
    Agree d (scala n c t) (eval n e t) := by
  induction n generalizing c e t with
  | zero => exact .fail
  | succ n ih =>
    cases t with
    | sort s => exact .ok (.universe s)
    | var i =>
      rw [scala, List.getElem?_eq_getElem (show i < c.length from ht)]
      exact .ok (h i ht)
    | lam a b | pi a b =>
      obtain ⟨ha, hb⟩ := (show _ ∧ _ from ht)
      rw [scala, eval]
      have res := ih h a ha
      generalize scala n c a = La, eval n e a = Ra at res ⊢
      cases res with
      | fail => exact .fail
      | @ok v w hv =>
        cases w
        first | exact .ok (.lam hv hb h) | exact .ok (.pi hv hb h)
    | app f x =>
      obtain ⟨hf, hx⟩ := (show _ ∧ _ from ht)
      rw [scala, eval]
      have res := ih h f hf
      generalize scala n c f = Lf, eval n e f = Rf at res ⊢
      cases res with
      | fail => exact .fail
      | @ok v w hv =>
        cases w with
        | mk t proof =>
          simp only [bind, Option.bind_some]
          have res := ih h x hx
          generalize scala n c x = Lx, eval n e x = Rx at res ⊢
          cases res with
          | fail => exact .fail
          | @ok u z hu =>
            cases z
            simp only at hv hu
            cases hv with
            | «universe» | pi => exact .fail
            | level hl => exact .ok (.app rfl (.level hl) hu)
            | app h i j => exact .ok (.app rfl (.app h i j) hu)
            | @lam _ _ b env ρ _ hb he =>
              have more : Related d env ρ := he
              simp only [Option.bind_some]
              have res := ih (more.cons hu) b hb
              generalize scala n _ b = Lb, eval n _ b = Rb at res ⊢
              cases res with
              | fail => exact .fail
              | @ok q r hr => cases r; exact .ok hr

theorem open_evaluation {d c e} (h : Related d c e) (n k : Nat) (t : Tm)
    (ht : inScope (c.length+k) t) :
    Agree (d+k) (scala n (opened c d k) t) (eval n (Opening.extend k e) t) := by
  apply evaluation (h.openMany k)
  simpa [opened, Tautic.Control.prepend, Nat.add_comm] using ht

def quoteAt : Nat → Nat → Runtime → Option Tm
  | 0, _, _ => none
  | _+1, _, .universe s => some (sort s)
  | _+1, d, .level i => some (var (d-i-1))
  | n+1, d, .app f x => do
    return app (← quoteAt n d f) (← quoteAt n d x)
  | n+1, d, .lam a b c => do
    let t ← quoteAt n d a
    let v ← scala n (.level d :: c) b
    return lam t (← quoteAt n (d+1) v)
  | n+1, d, .pi a b c => do
    let t ← quoteAt n d a
    let v ← scala n (.level d :: c) b
    return pi t (← quoteAt n (d+1) v)

theorem quote_head {n d v t} (h : quoteAt n d v = some t) :
    isLambda t = functionHead v := by
  cases n with
  | zero => contradiction
  | succ n =>
    cases v <;> simp [quoteAt, Option.bind_eq_some_iff] at h <;>
      grind [isLambda, functionHead]

theorem quotation {d v w} (r : Rel d v w) (n : Nat) :
    quoteAt n d v = (reify n w).map Subtype.val := by
  induction n generalizing d v w with
  | zero => rfl
  | succ n ih =>
    cases r with
    | «universe» | level => rfl
    | @app f g x y h rf rx =>
      have k := ih rf
      rw [quoteAt, k, ih rx, reify]
      cases eg : reify n g <;> cases ey : reify n y <;> simp
      rename_i a b
      have head := quote_head (show quoteAt n _ f = some a.val by rw [k, eg]; rfl)
      simp [head, h]
    | @lam a v b c e ra hb he | @pi a v b c e ra hb he =>
      have env : Related _ c e := he
      have ev := evaluation env.openOne n b hb
      rw [quoteAt, ih ra, reify]
      cases reify n v <;> simp
      generalize scala n _ b = l, eval n _ b = r at ev ⊢
      cases ev with
      | fail => rfl
      | @ok x z rx =>
        cases z with
        | mk y p =>
          simp only [Option.bind_some]
          rw [ih rx]
          simp only [Option.unattach, Option.map_some, Option.bind_some]

open Tautic.Control

def runJob (fuel : Nat) : Job Runtime Tm Unit → Option Runtime
  | .eval xs t [] => scala fuel xs t
  | _ => none

theorem generated_open (a : Input Runtime Tm Unit) (e : Env)
    (vars : a.fresh = Runtime.level) (h : Related a.depth a.captured e)
    (ht : inScope (a.captured.length+a.count) a.body) (n m : Nat) :
    (runJob n (execute a openMany)).bind (quoteAt m (a.depth+a.count)) =
      (eval n (Opening.extend a.count e) a.body).bind
        (fun v => (reify m v.val).map Subtype.val) := by
  simp only [openMany, execute, binders, vars, runJob]
  have ev := open_evaluation h n a.count a.body ht
  unfold opened at ev
  generalize scala n _ a.body = l, eval n _ a.body = r at ev ⊢
  cases ev with
  | fail => rfl
  | ok r => exact quotation r m

theorem generated_beta (a : Input Runtime Tm Unit) (e : Env) (v : Val)
    (h : Related a.depth a.captured e) (hr : Rel a.depth a.argument v)
    (ht : inScope (a.captured.length+1) a.body) (n : Nat) :
    Agree a.depth (runJob n (execute a beta)) (eval n (push v e) a.body) :=
  evaluation (h.cons hr) n a.body ht

end Tautic.Dependent.NbE.Closure