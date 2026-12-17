import Tautic.KernelCertified
import Tautic.KernelElimination

namespace Tautic.Kernel
open Term

/- Reduction simulation into the dependent product fragment. An explicit
   identity redex represents each delta step. Empty elimination uses the
   impredicative encoding and keeps both copies of the scrutinee. -/
def idRedex (a x : Term) := app (lam a (var 0)) x
def elimEmpty (m x : Term) := casesOn "False" [] m x []
def elimPoly (m x : Term) := app x (app m x)

inductive Tr (r : Rules) : Term → Term → Prop where
  | var (i) : Tr r (.var i) (.var i)
  | sort (i) : Tr r (sort i) (sort i)
  | empty : Tr r (ind "False") Model.absurdType
  | pi {a a' b b'} : Tr r a a' → Tr r b b' → Tr r (pi a b) (pi a' b')
  | lam {a a' b b'} : Tr r a a' → Tr r b b' → Tr r (lam a b) (lam a' b')
  | app {f f' x x'} : Tr r f f' → Tr r x x' → Tr r (app f x) (app f' x')
  | letE {a a' x x' b b'} : Tr r a a' → Tr r x x' → Tr r b b' →
      Tr r (letE a x b) (app (lam a' b') x')
  | delta {f a t t'} : r.unfoldDef f = some t → inScope 0 a → inScope 0 t' → Tr r t t' →
      Tr r (const f) (idRedex a t')
  | elim {m m' x x'} : Tr r m m' → Tr r x x' → Tr r (elimEmpty m x) (elimPoly m' x')

variable {r : Rules} {t t' u u' x x' : Term}

theorem sub_lam (σ a b) :
    subst σ (lam a b) = lam (subst σ a) (subst (lift 1 σ) b) := by
  simp [lam,sub_node,plain,bindOne,lift_zero]
theorem sub_pi (σ a b) :
    subst σ (pi a b) = pi (subst σ a) (subst (lift 1 σ) b) := by
  simp [pi,sub_node,plain,bindOne,lift_zero]
theorem sub_let (σ a x b) :
    subst σ (letE a x b) = letE (subst σ a) (subst σ x) (subst (lift 1 σ) b) := by
  simp [letE,sub_node,plain,bindOne,lift_zero]
theorem sub_empty (σ m x) :
    subst σ (elimEmpty m x) = elimEmpty (subst σ m) (subst σ x) := by
  rw [elimEmpty,sub_cases]; rfl

theorem tr_sub (h : Tr r t t') {σ τ} (s : ∀ i, Tr r (σ i) (τ i))
    (up : ∀ {σ τ : Sub}, (∀ i, Tr r (σ i) (τ i)) →
      ∀ i, Tr r (lift 1 σ i) (lift 1 τ i)) :
    Tr r (subst σ t) (subst τ t') := by
  induction h generalizing σ τ with
  | var i => exact s i
  | sort => exact .sort _
  | empty => exact .empty
  | pi _ _ p q => rw [sub_pi,sub_pi]; exact .pi (p s) (q (up s))
  | lam _ _ p q => rw [sub_lam,sub_lam]; exact .lam (p s) (q (up s))
  | app _ _ p q => rw [sub_app,sub_app]; exact .app (p s) (q s)
  | letE _ _ _ p q z =>
    rw [sub_let,sub_app,sub_lam]
    exact .letE (p s) (q s) (z (up s))
  | @delta f a t t' p ha ht h _ =>
    rw [sub_closed (t := idRedex a t') (by simp [idRedex,app,lam,inScope,plain,bindOne,ha,ht])]
    exact .delta p ha ht h
  | elim _ _ p q =>
    rw [sub_empty,elimPoly,sub_app,sub_app]
    exact .elim (p s) (q s)

theorem tr_ren (h : Tr r t t') (ρ : Ren) : Tr r (rename ρ t) (rename ρ t') := by
  induction h generalizing ρ with
  | var i => exact .var _
  | sort => exact .sort _
  | empty => exact .empty
  | @delta f a t t' p ha ht h _ =>
    rw [rename_as_sub (idRedex _ _),
      sub_closed (t := idRedex a t') (by simp [idRedex,app,lam,inScope,plain,bindOne,ha,ht])]
    exact .delta p ha ht h
  | pi _ _ p q =>
    simp only [pi,ren_node,plain,bindOne,List.map_cons,List.map_nil,Embed.up_zero]
    exact .pi (p _) (q _)
  | lam _ _ p q =>
    simp only [lam,ren_node,plain,bindOne,List.map_cons,List.map_nil,Embed.up_zero]
    exact .lam (p _) (q _)
  | app _ _ p q =>
    simp only [app,ren_node,plain,List.map_cons,List.map_nil,Embed.up_zero]
    exact .app (p _) (q _)
  | letE _ _ _ p q z =>
    simp only [letE,app,lam,ren_node,plain,bindOne,List.map_cons,List.map_nil,Embed.up_zero]
    exact .letE (p _) (q _) (z _)
  | elim _ _ p q =>
    simp only [elimEmpty,casesOn,elimPoly,app,ren_node,plain,List.map_cons,List.map_nil,
      List.append_nil,List.nil_append,Embed.up_zero]
    exact .elim (p _) (q _)

theorem Tr.substitute (h : Tr r t t') {σ τ : Sub} (s : ∀ i, Tr r (σ i) (τ i)) :
    Tr r (subst σ t) (subst τ t') := by
  apply tr_sub h s
  intro σ τ a i
  cases i with
  | zero => exact .var _
  | succ i => simpa [lift] using tr_ren (a i) (· + 1)

theorem Tr.instantiate (h : Tr r t t') (a : Tr r x x') :
    Tr r (inst t x) (inst t' x') := by
  apply h.substitute
  intro i
  cases i with
  | zero => exact a
  | succ i => simp [replace]; exact .var _

end Tautic.Kernel
