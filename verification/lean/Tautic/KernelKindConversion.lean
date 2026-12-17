import Tautic.KernelKinds

namespace Tautic.Kernel.CC

mutual
  inductive EqE : {k : K} → Expr k → Expr k → Prop where
    | refl {k} (p : Expr k) : EqE p p
    | symm {k} {p q : Expr k} : EqE p q → EqE q p
    | trans {k} {p q s : Expr k} : EqE p q → EqE q s → EqE p s
    | beta {k l} (b : Expr l) (x : Expr k) : EqE (.app (.lam k b) x) (sub (single x) b)
    | eta {k l} (f : Expr (.arr k l)) : EqE (.lam k (.app (ren Nat.succ f) (.var k 0))) f
    | proof (a b : Expr .one) : EqE a b
    | app {k l} {f g : Expr (.arr k l)} {x y : Expr k} : EqE f g → EqE x y → EqE (.app f x) (.app g y)
    | lam {k l} {b c : Expr l} : EqE b c → EqE (.lam k b) (.lam k c)
    | all {k} {a c : Form k} {b d : Expr .prop} : EqF a c → EqE b d → EqE (.all a b) (.all c d)
  inductive EqF : {k : K} → Form k → Form k → Prop where
    | prop : EqF .prop .prop
    | el {p q} : EqE p q → EqF (.el p) (.el q)
    | prod {k l} {a c : Form k} {b d : Form l} :
        EqF a c → EqF b d → EqF (.prod a b) (.prod c d)
end

variable {r : Rules}

mutual
  theorem EqE.sound {k} {p q : Expr k} (e : EqE p q) (ρ : Val r) :
      eval ρ p = eval ρ q := by
    match e with
    | .refl _ => rfl
    | .symm a => exact (a.sound ρ).symm
    | .trans a b => exact (a.sound ρ).trans (b.sound ρ)
    | .beta b x => exact CC.beta ρ x b
    | .eta f => exact CC.eta ρ f
    | .proof a b => exact Subsingleton.elim (α := Unit) _ _
    | .app a b => simp only [eval,a.sound ρ,b.sound ρ]
    | .lam a =>
      funext x
      exact a.sound (add ρ x)
    | .all a b =>
      simp only [eval]
      congr 1
      funext x
      rw [a.sound ρ,b.sound (add ρ x)]

  theorem EqF.sound {k} {a b : Form k} (e : EqF a b) (ρ : Val r) :
      interp ρ a = interp ρ b := by
    match e with
    | .prop => rfl
    | .el a => funext x; exact a.sound ρ
    | .prod a b =>
      funext f
      simp only [interp]
      congr 1
      funext x
      rw [a.sound ρ,b.sound (add ρ x)]
end

end Tautic.Kernel.CC
