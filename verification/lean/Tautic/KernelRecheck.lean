import Tautic.KernelFundamental
import Tautic.KernelKindCheck
import Tautic.Checker

/- Reconstruct the annotations from unannotated Tautic terms. Rejection
   simply means there is no certificate along this path. -/
namespace Tautic.Kernel.CC
open Tautic.Dependent Embed

structure Checked (Γ : Context) (t : Tm) where
  a : Tm
  k : K
  A : Form k
  v : Expr k
  proof : Derives Γ t a A v

structure Kinded (Γ : Context) (a : Tm) where
  k : K
  A : Form k
  proof : Formed Γ a A

structure Found (Γ : Context) (i : Nat) where
  a : Tm
  k : K
  A : Form k
  proof : Local Γ i a A

def lookup : (Γ : Context) → (i : Nat) → Option (Found Γ i)
  | [], _ => none
  | d::_, 0 => some ⟨wk d.t,d.k,renF Nat.succ d.a,.here⟩
  | _::Γ, i+1 => do
    let h ← lookup Γ i
    return ⟨wk h.a,h.k,renF Nat.succ h.A,.there h.proof⟩

variable {Γ : Context} {t a b f x : Tm} {k l : K} {A : Form k}

def expectAt (n : Nat) {b : Tm} {B : Form k} {v : Expr k}
    (h : Derives Γ t b B v) (a : Tm) (A : Form k) :
    Option {w // Derives Γ t a A w} := do
  if p : b = a ∧ B = A then
    return ⟨v,by rw [← p.1,← p.2]; exact h⟩
  let eq ← compareForm n B A
  let ty ← Checker.kind (Checker.infer n) (Γ.map Entry.t) a
  let c ← NbE.certify n b a
  return ⟨v,.conv h ty.property c.down eq.down⟩

def Checked.expect (c : Checked Γ t) (n : Nat) (a : Tm) {k} (A : Form k) :
    Option {v // Derives Γ t a A v} :=
  match c with
  | ⟨_,l,_,_,h⟩ =>
    if q : l = k then by
      subst l
      exact expectAt n h a A
    else none

def abstract (p : Formed Γ a A) :
    Checked (bind a A Γ) t → Checked Γ (.lam a t)
  | ⟨b,_,.el v,z,h⟩ => ⟨.pi a b,.one,.el (.all A v),.default .one,.intro p h⟩
  | ⟨b,_,.prop,v,h⟩ => ⟨.pi a b,_,.prod A .prop,.lam k v,.lam (by decide) p h⟩
  | ⟨b,_,.prod B C,v,h⟩ =>
    ⟨.pi a b,_,.prod A (.prod B C),.lam k v,.lam (by simp) p h⟩

def applyDirect (n : Nat) (fn : Checked Γ f) (arg : Checked Γ x) :
    Option (Checked Γ (.app f x)) :=
  match fn with
  | ⟨.pi a b,_,.el (.all A p),_,h⟩ => do
    let u ← arg.expect n a A
    return ⟨Dependent.inst b x,.one,.el (sub (single u.val) p),.default .one,.elim h u.property⟩
  | ⟨.pi a b,_,.prod A B,v,h⟩ => do
    let u ← arg.expect n a A
    return ⟨Dependent.inst b x,_,subF (single u.val) B,.app v u.val,.app h u.property⟩
  | _ => none

def applyChecked (n : Nat) (fn : Checked Γ f) (arg : Checked Γ x) :
    Option (Checked Γ (.app f x)) := do
  if let some c := applyDirect n fn arg then return c
  let a ← NbE.normalize n fn.a
  let kind ← Checker.kind (Checker.infer n) (Γ.map Entry.t) a.val
  let b := simplifyF n fn.A
  let h := Derives.conv fn.proof kind.property a.property.1 b.property
  applyDirect n ⟨a.val,_,b.val,fn.v,h⟩ arg

theorem Formed.of_el {p} (h : Formed Γ a (.el p)) : Derives Γ a CC.prop .prop p := by
  cases h with | el h => exact h

def formPi (p : Formed Γ a A) :
    Kinded (bind a A Γ) b → Kinded Γ (.pi a b)
  | ⟨_,.el q,h⟩ => ⟨_,.el (.all A q),.el (.all p h.of_el)⟩
  | ⟨_,.prop,h⟩ => ⟨_,_,.prod (by decide) p h⟩
  | ⟨_,.prod _ _,h⟩ => ⟨_,_,.prod (by simp) p h⟩

abbrev Result (Γ : Context) (t : Tm) := Option (Checked Γ t) × Option (Kinded Γ t)

def fromTerm (n : Nat) (h : Option (Checked Γ t)) : Result Γ t :=
  (h, do
    let c ← h
    let x ← c.expect n prop .prop
    return ⟨_,.el x.val,.el x.property⟩)

def fromType (p : Kinded Γ t) : Result Γ t :=
  (match p with
    | ⟨_,.el c,h⟩ => some ⟨_,_,_,c,h.of_el⟩
    | _ => none, some p)

def synth (n : Nat) (Γ : Context) (t : Tm) : Result Γ t :=
  match t with
  | .var i => fromTerm n (do
    let h ← lookup Γ i
    return ⟨h.a,h.k,h.A,.var h.k i,.var h.proof⟩)
  | .pi a b =>
    match (synth n Γ a).2 with
    | none => (none,none)
    | some p =>
      match (synth n (bind a p.A Γ) b).2 with
      | some q => fromType (formPi p.proof q)
      | none => (none,none)
  | .lam a t => fromTerm n (do
    let p ← (synth n Γ a).2
    let h ← (synth n (bind a p.A Γ) t).1
    return abstract p.proof h)
  | .app f x => fromTerm n (do
    let h ← (synth n Γ f).1
    let y ← (synth n Γ x).1
    applyChecked n h y)
  | .sort .prop => (none,some ⟨_,_,.prop⟩)
  | .sort (.type _) => (none,none)

def infer (n : Nat) (Γ : Context) (t : Tm) := (synth n Γ t).1
def classify (n : Nat) (Γ : Context) (a : Tm) := (synth n Γ a).2

def verified (n : Nat) (Γ : Context) (t : Tm) := (infer n Γ t).isSome

def accepted (t a : Tm) (n : Nat := 32) : Bool :=
  (classify n [] a).any fun p => (infer n [] t).any fun c => (c.expect n a p.A).isSome

theorem verified_sn {r n} (ok : Stable r) (h : verified n Γ t) : SN r (raw t) := by
  obtain ⟨c,_⟩ := Option.isSome_iff_exists.mp h
  exact strong_normalization ok c.proof

theorem accepted_sound {r n} (ok : Stable r) (h : accepted t a n) :
    Typed [] t a ∧ SN r (raw t) := by
  unfold accepted at h
  cases e : classify n [] a with
  | none => simp [e] at h
  | some p =>
    cases g : infer n [] t with
    | none => simp [e,g] at h
    | some c =>
      have he : (c.expect n a p.A).isSome := by simpa [e,g] using h
      exact ⟨((c.expect n a p.A).get he).property.typed,strong_normalization ok c.proof⟩

set_option maxRecDepth 4096 in
theorem rejects_absurd (t : Tm) (n : Nat) : accepted t (.pi prop (.var 0)) n = false := by
  have target : classify n [] (.pi prop (.var 0)) =
      some ⟨_,absurdForm,.el (.all .prop (.var .here))⟩ := by rfl
  unfold accepted
  rw [target]
  cases infer n [] t with
  | none => rfl
  | some c =>
    change (c.expect n (.pi prop (.var 0)) absurdForm).isSome = false
    cases c.expect n (.pi prop (.var 0)) absurdForm with
    | none => rfl
    | some h => exact False.elim (consistency h.property)

end Tautic.Kernel.CC
