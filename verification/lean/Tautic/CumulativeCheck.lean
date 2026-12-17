import Tautic.Cumulative

namespace Tautic.Dependent.Cumulative
open Quasi (Full Formed Valid)
open Tm

structure HasType (Γ : Ctx) (t a : Tm) : Prop where
  term : Full Γ t a
  formed : Formed Γ a

abbrev Result (Γ : Ctx) (t : Tm) := {a // Valid Γ → HasType Γ t a}
abbrev Engine := (Γ : Ctx) → (t : Tm) → Option (Result Γ t)

def kind (run : Engine) (Γ : Ctx) (a : Tm) : Option { i // Valid Γ → Full Γ a (.sort i) } := do
  let ⟨t,h⟩ ← run Γ a
  match t with
  | sort i => return ⟨i,fun p => (h p).term⟩
  | _ => none

def castTo (run : Engine) (n : Nat) {Γ t a} (h : Valid Γ → HasType Γ t a) (b : Tm) :
    Option (PLift (Valid Γ → HasType Γ t b)) := do
  if e : a = b then return ⟨e ▸ h⟩
  let ⟨x,hx⟩ ← NbE.normalize n a
  let ⟨y,hy⟩ ← NbE.normalize n b
  let ⟨s⟩ ← certifyNF n x y
  let ⟨_,px⟩ ← kind run Γ x
  let ⟨_,py⟩ ← kind run Γ y
  let ⟨_,pb⟩ ← kind run Γ b
  return ⟨fun v =>
    let k := coerce s (.conv (h v).term (px v) hx.1) ⟨_,px v⟩ ⟨_,py v⟩
    ⟨.conv k (pb v) hy.1.symm,_,pb v⟩⟩

theorem result_app {Γ a b f x} (h : HasType Γ f (.pi a b)) (k : HasType Γ x a) :
    HasType Γ (.app f x) (inst b x) := by
  obtain ⟨_,p⟩ := h.formed
  obtain ⟨⟨_,d⟩,⟨_,c⟩⟩ := p.prod
  exact ⟨.app d c h.term k.term,_,c.applyArg k.term⟩

def infer : Nat → Engine
  | 0, _, _ => none
  | _+1, _, .sort i =>
    match e : succK i with
    | some j => some ⟨.sort j,fun _ => ⟨(Quasi.succ_eq e) ▸ Full.sort,_,.sort⟩⟩
    | none => none
  | _+1, Γ, .var i => do
    let ⟨a,h⟩ ← Checker.lookup Γ i
    return ⟨a, fun p => ⟨.var h,p h⟩⟩
  | n+1, Γ, .pi a b => do
    let ⟨i,h⟩ ← kind (infer n) Γ a
    let ⟨j,k⟩ ← kind (infer n) (a :: Γ) b
    return ⟨.sort (piSort i j),fun p => ⟨.pi (h p) (k (p.extend ⟨_,h p⟩)),_,.sort⟩⟩
  | n+1, Γ, .lam a t => do
    let ⟨_,h⟩ ← kind (infer n) Γ a
    let ⟨b,k⟩ ← infer n (a :: Γ) t
    return ⟨.pi a b,by
      intro p
      have w := k (p.extend ⟨_,h p⟩)
      obtain ⟨_,c⟩ := w.formed
      exact ⟨.lam (h p) c w.term,_,.pi (h p) c⟩⟩
  | n+1, Γ, .app f x => do
    let ⟨ft,hf⟩ ← infer n Γ f
    let ⟨nf,_⟩ ← NbE.normalize n ft
    match nf with
    | .pi a b =>
      let ⟨p⟩ ← castTo (infer n) n hf (.pi a b)
      let ⟨_,hx⟩ ← infer n Γ x
      let ⟨q⟩ ← castTo (infer n) n hx a
      let ⟨r,_⟩ ← NbE.normalize n (inst b x)
      let ⟨k⟩ ← castTo (infer n) n (fun v => result_app (p v) (q v)) r
      return ⟨r,k⟩
    | _ => none

def check (n : Nat) (Γ : Ctx) (t a : Tm) : Bool :=
  (infer n Γ t).any fun v => (castTo (infer n) n v.property a).isSome

theorem sound {n t a} (h : check n [] t a) : HasType [] t a := by
  unfold check at h
  cases e : infer n [] t with
  | none => simp [e] at h
  | some v =>
    rw [e] at h
    exact ((castTo (infer n) n v.property a).get h).down Quasi.empty_valid

theorem checked_normal {r n t a} (ok : Kernel.Stable r) (h : check n [] t a) :
    Kernel.SN r (Kernel.Embed.raw t) ∧ Kernel.SN r (Kernel.Embed.raw a) := by
  have p := sound h
  obtain ⟨_,q⟩ := p.formed
  exact ⟨normal ok p.term,normal ok q⟩

theorem consistent (n t) : check n [] t Sem.absurdTy = false := by
  cases h : check n [] t Sem.absurdTy with
  | false => rfl
  | true => exact False.elim (Sem.full_consistency (sound h).term)

namespace Tests
def low := sort (.type 0)
def high := sort (.type 8)
def p := sort .prop
def constProp := lam p p
def nested := lam p (lam (var 0) p)
def result := pi p high

-- The second binder depends on the first. The only change allowed in
-- these product comparisons is a lift in the final codomain.
theorem right_lift : check 32 [] constProp result := by decide +kernel
theorem nested_lift : check 32 [] nested (pi p (pi (var 0) high)) := by decide +kernel
theorem passed_as_arg :
    check 32 [] (app (lam result (app (var 0) (pi p (var 0)))) constProp) high := by
  decide +kernel
theorem below_bound : check 32 [] (lam p low) (pi p low) = false := by decide +kernel
theorem unequal_domain : check 32 [] constProp (pi low high) = false := by decide +kernel
theorem no_prop_lift : check 32 [] (lam p (var 0)) result = false := by decide +kernel

end Tests

end Tautic.Dependent.Cumulative
