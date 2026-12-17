import Tautic.KernelUniverses
import Tautic.Dependent

namespace Tautic.Kernel.Embed
open Tautic.Dependent

def raw : Tm → Term
  | .var i => .var i
  | .sort s => sort s
  | .pi a b => pi (raw a) (raw b)
  | .lam a b => lam (raw a) (raw b)
  | .app f x => app (raw f) (raw x)

theorem up_one (ρ : Dependent.Ren) : up 1 ρ = liftR ρ := by
  funext i
  cases i <;> simp [up,liftR]

theorem up_zero (ρ : Dependent.Ren) : up 0 ρ = ρ := by
  funext i; simp [up]

theorem ren_raw (t : Tm) (ρ) : raw (ren ρ t) = rename ρ (raw t) := by
  induction t generalizing ρ with
  | var => rfl
  | sort => rfl
  | _ => simp [ren,raw,lam,pi,app,plain,bindOne,ren_node,up_zero,up_one, *]

theorem lift_one (σ : Dependent.Sub) :
    lift 1 (raw ∘ σ) = raw ∘ liftS σ := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [lift, liftS, wk, ren_raw]

theorem sub_raw (t : Tm) (σ) : raw (sub σ t) = subst (raw ∘ σ) (raw t) := by
  induction t generalizing σ with
  | var => rfl
  | sort => rfl
  | _ => simp [sub,raw,lam,pi,app,plain,bindOne,sub_node,lift_zero,lift_one, *]

theorem inst_raw (t x : Tm) :
    raw (Dependent.inst t x) = Kernel.inst (raw t) (raw x) := by
  rw [Dependent.inst,sub_raw]
  have eq : raw ∘ single x = replace [raw x] := by
    funext i; cases i <;> simp [single,raw,replace]
  rw [eq]; rfl

theorem scope {Γ t a} (h : Typed Γ t a) : inScope Γ.length (raw t) := by
  induction h with
  | universeK => simp [raw,sort,inScope]
  | variableK m =>
    simp only [raw,inScope]
    induction m with
    | here => simp
    | there _ ih => simpa
  | appK _ _ ih jh => exact scope_app.mpr ⟨ih,jh⟩
  | piK _ _ ih jh | lamK _ _ ih jh =>
    simp only [List.length_cons] at jh
    simp [raw,pi,lam,inScope,plain,bindOne,ih,jh]
  | cumulative _ _ h => exact h
  | conversion _ _ _ h _ => exact h

end Tautic.Kernel.Embed
