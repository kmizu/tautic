import Tautic.Dependent

namespace Tautic.Dependent.NbE
open Tm

-- Neutrals use indices. Opening a closure weakens its captured environment.
inductive Val where
  | universe (s : SortK)
  | free (i : Nat)
  | spine (f x : Val)
  | fn (a : Val) (b : Tm) (e : Nat → Val)
  | prod (a : Val) (b : Tm) (e : Nat → Val)

abbrev Env := Nat → Val

def meaning : Val → Tm
  | .universe s => sort s
  | .free i => var i
  | .spine f x => app (meaning f) (meaning x)
  | .fn a b e => lam (meaning a) (sub (liftS (fun i => meaning (e i))) b)
  | .prod a b e => pi (meaning a) (sub (liftS (fun i => meaning (e i))) b)

def shift : Val → Val
  | .universe s => .universe s
  | .free i => .free (i+1)
  | .spine f x => .spine (shift f) (shift x)
  | .fn a b e => .fn (shift a) b (fun i => shift (e i))
  | .prod a b e => .prod (shift a) b (fun i => shift (e i))

theorem shift_correct (v : Val) : meaning (shift v) = wk (meaning v) := by
  have under (e : Env) (h : ∀ i, meaning (shift (e i)) = wk (meaning (e i))) :
      liftS (fun i => meaning (shift (e i))) = ren (liftR Nat.succ) ∘ liftS (fun i => meaning (e i)) := by
    funext i; cases i <;> simp [liftS, ren, liftR, ren_wk, h]
  induction v with
  | fn a b e ha he | prod a b e ha he =>
    simp only [shift, meaning, wk, ren, rs, under e he, ha]
  | _ => simp_all [shift, meaning, wk, ren]

def push (x : Val) (e : Env) : Env
  | 0 => x
  | i+1 => e i

def fresh (e : Env) := push (.free 0) (shift ∘ e)

theorem open_correct (e : Env) : meaning ∘ fresh e = liftS (fun i => meaning (e i)) := by
  funext i; cases i <;> simp [fresh, push, liftS, meaning, shift_correct]

theorem apply_correct (a x : Val) (b : Tm) (e : Env) :
    Conv (app (meaning (.fn a b e)) (meaning x)) (sub (meaning ∘ push x e) b) := by
  refine .trans (.beta _ _ _) ?_
  unfold inst
  rw [ss]
  have h : sub (single (meaning x)) ∘ liftS (fun i => meaning (e i)) = meaning ∘ push x e := by
    funext i; cases i with
    | zero => rfl
    | succ i => exact cancel _ _
  rw [h]; exact .refl _

-- Failure (including fuel exhaustion) supplies no evidence.
abbrev Result (t : Tm) := { v : Val // Conv t (meaning v) }

def eval : Nat → (e : Env) → (t : Tm) → Option (Result (sub (meaning ∘ e) t))
  | 0, _, _ => none
  | _+1, _, sort s => some ⟨.universe s, .refl _⟩
  | _+1, e, var i => some ⟨e i, .refl _⟩
  | n+1, e, pi a b => do
    let ⟨v, h⟩ ← eval n e a
    return ⟨.prod v b e, .piC h (.refl _)⟩
  | n+1, e, lam a b => do
    let ⟨v, h⟩ ← eval n e a
    return ⟨.fn v b e, .lamC h (.refl _)⟩
  | n+1, e, app f x => do
    let ⟨v, hv⟩ ← eval n e f
    let ⟨u, hu⟩ ← eval n e x
    match v with
    | .fn a b c =>
      let ⟨w, hw⟩ ← eval n (push u c) b
      return ⟨w, .trans (.appC hv hu) (.trans (apply_correct a u b c) hw)⟩
    | .free i => return ⟨.spine (.free i) u, .appC hv hu⟩
    | .spine g y => return ⟨.spine (.spine g y) u, .appC hv hu⟩
    | _ => none

def isLambda : Tm → Bool
  | lam .. => true
  | _ => false

inductive Normal : Tm → Prop where
  | universe (s) : Normal (sort s)
  | free (i) : Normal (var i)
  | fn {a b} : Normal a → Normal b → Normal (lam a b)
  | prod {a b} : Normal a → Normal b → Normal (pi a b)
  | spine {f x} : Normal f → Normal x → isLambda f = false → Normal (app f x)

abbrev Readback (t : Tm) := { r : Tm // Conv t r ∧ Normal r }

def reify : Nat → (v : Val) → Option (Readback (meaning v))
  | 0, _ => none
  | _+1, .universe s => some ⟨sort s, .refl _, .universe s⟩
  | _+1, .free i => some ⟨var i, .refl _, .free i⟩
  | n+1, .spine f x => do
    let ⟨a, ha⟩ ← reify n f
    let ⟨b, hb⟩ ← reify n x
    if h : isLambda a = false then
      return ⟨app a b, .appC ha.1 hb.1, .spine ha.2 hb.2 h⟩
    else none
  | n+1, .fn a b e => do
    let ⟨t, ht⟩ ← reify n a
    let ⟨v, hv⟩ ← eval n (fresh e) b
    let ⟨r, hr⟩ ← reify n v
    return ⟨lam t r, .lamC ht.1 (.trans (by rw [open_correct] at hv; exact hv) hr.1), .fn ht.2 hr.2⟩
  | n+1, .prod a b e => do
    let ⟨t, ht⟩ ← reify n a
    let ⟨v, hv⟩ ← eval n (fresh e) b
    let ⟨r, hr⟩ ← reify n v
    return ⟨pi t r, .piC ht.1 (.trans (by rw [open_correct] at hv; exact hv) hr.1), .prod ht.2 hr.2⟩

def normalize (n : Nat) (t : Tm) : Option (Readback t) := do
  let ⟨v, hv⟩ ← eval n Val.free t
  let ⟨r, hr⟩ ← reify n v
  return ⟨r, .trans (by change Conv (sub var t) _ at hv; rw [sub_id] at hv; exact hv) hr.1, hr.2⟩

-- Scala compares lambda bodies regardless of the parameter annotation.
theorem relabel (a b t : Tm) : Conv (lam a t) (lam b t) := by
  have idBody : inst (ren (liftR Nat.succ) t) (var 0) = t := by
    unfold inst; rw [sr]
    have h : single (var 0) ∘ liftR Nat.succ = var := by funext i; cases i <;> rfl
    rw [h, sub_id]
  refine .trans (.symm (.eta b (lam a t))) (.lamC (.refl _) ?_)
  exact .trans (.beta _ _ _) (by rw [idBody]; exact .refl _ : Conv (inst (ren (liftR Nat.succ) t) (var 0)) t)

def compareNF : Nat → (a b : Tm) → Option (PLift (Conv a b))
  | 0, _, _ => none
  | _+1, sort i, sort j => if h : i = j then some ⟨by rw [h]; exact .refl _⟩ else none
  | _+1, var i, var j => if h : i = j then some ⟨by rw [h]; exact .refl _⟩ else none
  | n+1, pi a b, pi c d => do
    let ⟨h⟩ ← compareNF n a c
    let ⟨k⟩ ← compareNF n b d
    return ⟨.piC h k⟩
  | n+1, app a b, app c d => do
    let ⟨h⟩ ← compareNF n a c
    let ⟨k⟩ ← compareNF n b d
    return ⟨.appC h k⟩
  | n+1, lam a b, lam c d => do
    let ⟨k⟩ ← compareNF n b d
    return ⟨.trans (relabel a c b) (.lamC (.refl _) k)⟩
  | _+1, lam .., sort _ | _+1, lam .., pi .. |
    _+1, sort _, lam .. | _+1, pi .., lam .. => none
  | n+1, lam a b, t => do
    let ⟨h⟩ ← compareNF n b (app (wk t) (var 0))
    return ⟨.trans (.lamC (.refl _) h) (.eta a t)⟩
  | n+1, t, lam a b => do
    let ⟨h⟩ ← compareNF n (app (wk t) (var 0)) b
    return ⟨.trans (.symm (.eta a t)) (.lamC (.refl _) h)⟩
  | _, _, _ => none

def certify (n : Nat) (a b : Tm) : Option (PLift (Conv a b)) := do
  let ⟨x, hx⟩ ← normalize n a
  let ⟨y, hy⟩ ← normalize n b
  let ⟨h⟩ ← compareNF n x y
  return ⟨.trans hx.1 (.trans h (.symm hy.1))⟩

def convertible (n : Nat) (a b : Tm) := (certify n a b).isSome

theorem convertible_sound {n a b} (h : convertible n a b) : Conv a b :=
  ((certify n a b).get h).down

theorem normalize_sound {n t r} (h : (normalize n t).map Subtype.val = some r) :
    Conv t r ∧ Normal r := by
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact v.property

def height : Tm → Nat
  | sort _ | var _ => 1
  | lam _ b => height b + 1
  | pi a b | app a b => max (height a) (height b) + 1

theorem compare_self (x : Tm) (n : Nat) (h : height x ≤ n) :
    (compareNF n x x).isSome := by
  induction x generalizing n with
  | sort | var => cases n <;> simp_all [height, compareNF]
  | lam a b _ ih =>
    cases n with
    | zero => simp [height] at h
    | succ n =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ih n (by simp [height] at h; exact h))
      simp [compareNF, hv]
  | pi a b i j | app a b i j =>
    cases n with
    | zero => simp [height] at h
    | succ n =>
      simp [height] at h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (i n (by omega))
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (j n (by omega))
      simp [compareNF, hv, hw]

theorem common_readback {n a b x}
    (ha : (normalize n a).map Subtype.val = some x)
    (hb : (normalize n b).map Subtype.val = some x)
    (h : height x ≤ n) : convertible n a b := by
  obtain ⟨⟨_, _⟩, ea, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨⟨_, _⟩, eb, eq⟩ := Option.map_eq_some_iff.mp hb
  simp only at eq h
  subst_vars
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (compare_self _ n h)
  simp [convertible, certify, ea, eb, hv]

end Tautic.Dependent.NbE