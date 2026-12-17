import Tautic.KernelBuiltin
import Tautic.KernelIndexExpansion

namespace Tautic.Kernel.Builtin
open Term Native
variable {r : Rules} {x y t : Term} {n : Nat} {es ds : Edges}


def walks : Head → Bool
  | .app | .lam | .pi | .letE | .intOp .. | .strOp .. => true
  | _ => false

def rebuild (h : Head) (es : Edges) :=
  match operation h with
  | none => node h es
  | some op =>
    let xs := es.map Prod.snd
    if xs.length == op.args.length && xs.map plain == es then apps op.wrapper xs
    else node h es

def expand : Nat → Term → Term
  | 0, t => t
  | _+1, var i => var i
  | k+1, node h es =>
    if walks h then rebuild h (es.map fun e => (e.1,expand k e.2))
    else node h es

theorem rebuild_steps (r h es) : Steps r (rebuild h es) (node h es) := by
  unfold rebuild
  split
  · exact .refl
  · rename_i op e
    dsimp only
    split
    · rename_i p
      obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp p
      have s := op.steps (r := r) (xs := es.map Prod.snd) (eq_of_beq l)
      rwa [applyNode,tag_eq e,eq_of_beq m] at s
    · exact .refl

theorem expand_steps (r n t) : Steps r (expand n t) t := by
  induction n generalizing t with
  | zero => exact .refl
  | succ n ih =>
    cases t with
    | var => exact .refl
    | node h es =>
      rw [expand]
      split
      · apply (rebuild_steps r _ _).trans
        apply Reduce.attach (l := [])
        induction es with
        | nil => exact .nil
        | cons e es k => exact .cons (ih _) k
      · exact .refl

end Tautic.Kernel.Builtin
