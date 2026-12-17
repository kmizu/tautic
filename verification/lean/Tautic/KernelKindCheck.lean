import Tautic.KernelKindConversion

namespace Tautic.Kernel.CC

deriving instance DecidableEq for Expr, Form

variable {k l : K}

theorem EqF.refl (A : Form k) : EqF A A := by
  induction A using Form.rec (motive_1 := fun _ _ => True) with
  | prop => exact .prop
  | el _ _ => exact .el (.refl _)
  | prod _ _ p q => exact .prod p q
  | _ => trivial

abbrev Reduced (e : Expr k) := {v : Expr k // EqE e v}
abbrev ReducedF (a : Form k) := {b : Form k // EqF a b}

def reduceApp (step : ∀ {j} (p : Expr j), Reduced p)
    (f : Expr (.arr k l)) (x : Expr k) : Reduced (.app f x) :=
  match f with
  | .lam _ b =>
    let y := step (sub (single x) b)
    ⟨y.val,.trans (.beta b x) y.property⟩
  | _ => ⟨_,.refl _⟩

def contract (f : Expr (.arr k l)) (x : Expr k) : Reduced (.lam k (.app f x)) :=
  let g := ren Nat.pred f
  if e : ren Nat.succ g = f then
    if h : x = .var k 0 then
      ⟨g,.trans (.lam (.app (e ▸ EqE.refl (ren Nat.succ g) : EqE f (ren Nat.succ g))
        (h.symm ▸ EqE.refl (.var k 0) : EqE x (.var k 0)))) (.eta g)⟩
    else ⟨_,.refl _⟩
  else ⟨_,.refl _⟩

def reduceLam (k : K) (b : Expr l) : Reduced (.lam k b) :=
  match b with
  | @Expr.app j _ f x =>
    if h : j = k then by subst k; exact contract f x
    else ⟨_,.refl _⟩
  | _ => ⟨_,.refl _⟩

-- Every result carries its own equality derivation. Stopping early leaves
-- a partially simplified expression without asserting it is normal.
mutual
  def simplify : Nat → ∀ {j} (e : Expr j), Reduced e
    | 0, _, e => ⟨_,.refl e⟩
    | _+1, .one, e => ⟨.default .one,.proof e _⟩
    | n+1, _, .all a b =>
      let a' := simplifyF n a
      let b' := simplify n b
      ⟨_,.all a'.property b'.property⟩
    | n+1, _, .lam k b =>
      let b' := simplify n b
      let y := reduceLam k b'.val
      ⟨_,.trans (.lam b'.property) y.property⟩
    | n+1, _, .app f x =>
      let f' := simplify n f
      let x' := simplify n x
      let y := reduceApp (@simplify n) f'.val x'.val
      ⟨_,.trans (.app f'.property x'.property) y.property⟩
    | _, _, e => ⟨_,.refl e⟩
  def simplifyF : Nat → ∀ {j} (a : Form j), ReducedF a
    | 0, _, a => ⟨_,.refl a⟩
    | _+1, _, .prop => ⟨_,.prop⟩
    | n+1, _, .el p => ⟨_,.el (simplify n p).property⟩
    | n+1, _, .prod a b => ⟨_,.prod (simplifyF n a).property (simplifyF n b).property⟩
end

theorem EqF.meet {k} {a b c : Form k} (p : EqF a c) (q : EqF b c) : EqF a b := by
  match p, q with
  | .prop, .prop => exact .prop
  | .el h, .el g => exact .el (.trans h (.symm g))
  | .prod x y, .prod z w => exact .prod (x.meet z) (y.meet w)

def compareForm (n : Nat) (a b : Form k) : Option (PLift (EqF a b)) :=
  let x := simplifyF n a
  let y := simplifyF n b
  if h : x.val = y.val then
    some ⟨x.property.meet (h.symm ▸ y.property : EqF b x.val)⟩
  else none

end Tautic.Kernel.CC
