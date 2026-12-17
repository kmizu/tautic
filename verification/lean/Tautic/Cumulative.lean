import Tautic.SemanticConsistency

namespace Tautic.Dependent.Cumulative
open Quasi (Full Formed Valid next)
open Tm

-- Domain conversion is symmetric. Cumulativity proceeds only through
-- the result type, exactly as in NbE.isSubtype on products.
inductive Below : Tm → Tm → Prop where
  | conv {a b} : Conv a b → Below a b
  | sort {i j} : leq i j → Below (.sort i) (.sort j)
  | pi {a b c d} : Conv a c → Below b d → Below (.pi a b) (.pi c d)

variable {Γ : Ctx} {a b c d t : Tm}

theorem open_var (p : Full Γ t (pi a b)) (ha : Formed Γ a) (hb : Formed (a :: Γ) b)
    (e : Conv a c) : Full (c :: Γ) (.app (wk t) (.var 0)) b ∧ Formed (c :: Γ) b := by
  obtain ⟨i,k⟩ := ha
  obtain ⟨j,l⟩ := hb
  have m : Full (c :: Γ) (wk a) (sort i) := k.weaken c
  have n : Full (wk a :: c :: Γ) (ren (liftR Nat.succ) b) (sort j) :=
    l.rename (liftRen (Γ := Γ) (Δ := c :: Γ) (r := Nat.succ) (fun h => .there h) _)
  have x : Full (c :: Γ) (.var 0) (wk a) :=
    .conv (.var .here) m (e.symm.rename _)
  have f := Full.app m n (p.weaken c) x
  have g : Full (c :: Γ) (inst (ren (liftR Nat.succ) b) (.var 0)) (sort j) := n.applyArg x
  rw [Parallel.undo_push] at f g
  exact ⟨f,j,g⟩

theorem coerce (s : Below a b) (p : Full Γ t a) (h : Formed Γ a) (k : Formed Γ b) :
    Full Γ t b := by
  induction s generalizing Γ t with
  | conv e =>
    obtain ⟨_,l⟩ := k
    exact .conv p l e
  | sort l => exact .lift p l
  | pi e _ ih =>
    obtain ⟨_,ha⟩ := h
    obtain ⟨_,hb⟩ := k
    obtain ⟨q,u⟩ := open_var p ha.prod.1 ha.prod.2 e
    obtain ⟨⟨_,x⟩,⟨j,y⟩⟩ := hb.prod
    exact .eta p x y (ih q u ⟨j,y⟩)

def certifyNF : Nat → (a b : Tm) → Option (PLift (Below a b))
  | 0, _, _ => none
  | _+1, .sort i, .sort j => if h : leq i j then some ⟨.sort h⟩ else none
  | n+1, .pi a b, .pi c d => do
    let ⟨h⟩ ← NbE.compareNF n a c
    let ⟨k⟩ ← certifyNF n b d
    return ⟨.pi h k⟩
  | n+1, a, b => do
    let ⟨h⟩ ← NbE.compareNF (n+1) a b
    return ⟨.conv h⟩

theorem normal {r} (ok : Kernel.Stable r) (h : Full [] t a) :
    Kernel.SN r (Kernel.Embed.raw t) := by
  have k := (Sem.computes ok h (Sem.ready_empty r)
    (Sem.identity_subst (Sem.ready_empty r) Quasi.empty_valid)).normal
  rw [Kernel.subst_id] at k
  exact k

end Tautic.Dependent.Cumulative
