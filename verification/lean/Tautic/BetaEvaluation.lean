import Tautic.BetaDescent

namespace Tautic.Dependent.Beta
open Tm
open Quasi (Full Formed Valid)
open Kernel.Embed (raw)

variable {Γ : Ctx} {a b c d f t u v x y : Tm} {i j : SortK}

open NbE


def Clean : Val → Prop
  | .universe _ | .free _ => True
  | .fn a _ e | .prod a _ e => Clean a ∧ ∀ i, Clean (e i)
  | .spine f x => Clean f ∧ Clean x ∧ isLambda (meaning f) = false

def CleanEnv (e : Env) := ∀ i, Clean (e i)

theorem Clean.shifted {v : Val} (p : Clean v) : Clean (shift v) := by
  induction v with
  | «universe» | free => trivial
  | fn _ _ _ i j | prod _ _ _ i j => exact ⟨i p.1,fun k => j k (p.2 k)⟩
  | spine f _ i j =>
    refine ⟨i p.1,j p.2.1,?_⟩
    rw [shift_correct]
    have h := p.2.2
    cases he : meaning f <;> simp [wk,ren,isLambda,he] at h ⊢

theorem CleanEnv.extend {e : Env} {v} (h : CleanEnv e) (k : Clean v) : CleanEnv (push v e) := by
  intro i; cases i with
  | zero => exact k
  | succ i => exact h i

theorem CleanEnv.opened {e : Env} (h : CleanEnv e) : CleanEnv (fresh e) :=
  CleanEnv.extend (e := shift ∘ e) (fun i => (h i).shifted) trivial

theorem value_beta (a b e w) :
    Step (app (meaning (.fn a b e)) (meaning w)) (sub (meaning ∘ push w e) b) := by
  have eq : meaning ∘ push w e = Quasi.push (meaning ∘ e) (meaning w) := by
    funext i; cases i <;> rfl
  rw [eq,← Quasi.plug_lift]
  exact .beta _ _ _

def Runs (e : Env) (t : Tm) := ∃ (z : Result (sub (meaning ∘ e) t)) (k : Nat),
    Clean z.val ∧ Many (sub (meaning ∘ e) t) (meaning z.val) ∧
    ∀ n, k ≤ n → eval n e t = some z

theorem runs (h : Acc Smaller t) (p : TypedTerm t) (e : Env) (a)
    (w : CleanEnv e) (eq : t = sub (meaning ∘ e) a) : Runs e a := by
  induction h generalizing e a with
  | intro t _ ih =>
    subst t
    cases a with
    | sort i => exact ⟨⟨.universe i,.refl _⟩,1,trivial,.refl,fun n l => by cases n; omega; rfl⟩
    | var i => exact ⟨⟨e i,.refl _⟩,1,w i,.refl,fun n l => by cases n; omega; rfl⟩
    | lam a b =>
      obtain ⟨⟨z,hz⟩,m,c,s,k⟩ := ih _ (.single (.inr (.fnA _ _))) (p.part (.fnA _ _)) e a w rfl
      refine ⟨⟨.fn z b e,.lamC hz (.refl _)⟩,m+1,⟨c,w⟩,s.fn _,?_⟩
      intro n l
      cases n with
      | zero => omega
      | succ n => simp [eval,k n (by omega)]
    | pi a b =>
      obtain ⟨⟨z,hz⟩,m,c,s,k⟩ := ih _ (.single (.inr (.piA _ _))) (p.part (.piA _ _)) e a w rfl
      refine ⟨⟨.prod z b e,.piC hz (.refl _)⟩,m+1,⟨c,w⟩,s.prod _,?_⟩
      intro n l
      cases n with
      | zero => omega
      | succ n => simp [eval,k n (by omega)]
    | app f x =>
      obtain ⟨⟨v,hv⟩,m,c,s,k⟩ := ih _ (.single (.inr (.funT _ _))) (p.part (.funT _ _)) e f w rfl
      obtain ⟨⟨y,hy⟩,l,d,g,j⟩ := ih _ (.single (.inr (.argT _ _))) (p.part (.argT _ _)) e x w rfl
      have red := (s.left _).trans (g.right _)
      have safe := red.typed p
      cases v with
      | «universe» => exact False.elim (safe.safe_app (.sort _))
      | prod => exact False.elim (safe.safe_app (.pi _ _))
      | free i | spine _ _ =>
        refine ⟨⟨.spine _ y,.appC hv hy⟩,max m l + 1,⟨c,d,rfl⟩,red,?_⟩
        intro n size
        cases n with
        | zero => omega
        | succ n => simp [eval,k n (by omega),j n (by omega)]
      | fn a b δ =>
        have step := value_beta a b δ y
        have r := red.tail step
        obtain ⟨⟨z,hz⟩,n,hc,hs,hk⟩ := ih _ (red.beta step) (r.typed p)
          (push y δ) b (CleanEnv.extend c.2 d) rfl
        refine ⟨⟨z,.trans (.appC hv hy) (.trans (apply_correct a y b δ) hz)⟩,
          max (max m l) n + 1,hc,r.trans hs,?_⟩
        intro i size
        cases i with
        | zero => omega
        | succ i => simp [eval,k i (by omega),j i (by omega),hk i (by omega)]

end Tautic.Dependent.Beta
