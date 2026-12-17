import Tautic.KernelModel

namespace Tautic.Kernel.Model
open Term

variable {r : Rules} {Γ : Ctx r} {A : Ty Γ} {t p q x : Term} {u : Elem A}

structure Space.{i} (r : Rules) where
  Val : Type i
  rel : Val → Candidate r
  point : Val

def Ty.fiber (A : Ty Γ) (ρ : Γ.World) : Space r :=
  ⟨A.Val ρ,A.rel ρ,A.point ρ⟩

-- Lean universe parameters track the size of each interpretation. The
-- natural label on the raw term does not itself enforce a universe rule.
def univ.{i,j} {s : Rules} (G : Ctx.{i} s) (k : Nat) : Ty.{i,j+1} G where
  raw := sort (.type k)
  Val _ := Space.{j} s
  rel _ _ := .top s
  point _ := ⟨PUnit,fun _ => .top s,PUnit.unit⟩

def decode {k} (t : Term) (v : Elem (univ Γ k)) : Ty Γ where
  raw := t
  Val ρ := (v ρ).Val
  rel ρ := (v ρ).rel
  point ρ := (v ρ).point

theorem Normal.sort (G : Ctx r) (k) : Normal G (Kernel.sort k) :=
  fun _ _ _ => passive_sn (h := .sort k) (cs := []) trivial (by simp)

theorem Realizes.propType (Γ : Ctx r) :
    Realizes (sort .prop) (univ Γ 0) (prop Γ).fiber := Normal.sort _ _

theorem Realizes.successor.{i,j} {s : Rules} (G : Ctx.{i} s) (k : Nat) (_ok : k < limit) :
    Realizes (sort (.type k)) (univ G (k+1)) (univ.{i,j} G k).fiber :=
  Normal.sort _ _

def Space.lift.{i,j} {s : Rules} (a : Space.{i} s) : Space.{max i j} s :=
  ⟨ULift.{j} a.Val,fun y => a.rel y.down,ULift.up a.point⟩

theorem Realizes.cumulative.{i,j,k} {s : Rules} {G : Ctx.{i} s}
    {m n : Nat} {a : Elem (univ.{i,j} G m)} {b : Term} (_le : m ≤ n)
    (h : Realizes b (univ G m) a) :
    Realizes b (univ G n) (fun ρ => Space.lift.{j,k} (a ρ)) := h.normal

theorem Realizes.piType (ok : Stable r) (i j : Nat) {B : Ty (extend A)}
    (ha : Realizes A.raw (univ Γ i) A.fiber)
    (hb : Realizes B.raw (univ (extend A) j) B.fiber) :
    Realizes (pi A.raw B.raw) (univ Γ (max i j)) (prod A B).fiber :=
  Normal.pi ok ha.normal hb.normal

theorem Realizes.piProof (ok : Stable r) (i : Nat)
    {v : Elem (prop Γ)} {B : Ty (extend (el p v))}
    (ha : Realizes p (prop Γ) v)
    (hb : Realizes B.raw (univ (extend (el p v)) i) B.fiber) :
    Realizes (pi p B.raw) (univ Γ i) (prod (el p v) B).fiber :=
  Normal.pi ok (A := el p v) ha.normal hb.normal

theorem Realizes.forallProp (ok : Stable r) {b : Elem (prop (extend A))}
    (ha : Normal Γ A.raw) (hb : Realizes q (prop (extend A)) b) :
    Realizes (pi A.raw q) (prop Γ) (all A b) :=
  Normal.pi ok ha hb.normal

theorem Realizes.introAll (ok : Stable r) {b : Elem (prop (extend A))}
    (ha : Normal Γ A.raw)
    (ht : Realizes t (el q b) (proofVal q b)) :
    Realizes (Kernel.lam A.raw t) (el (pi A.raw q) (all A b)) (proofVal _ _) :=
  Realizes.lam ok ha ht

theorem Realizes.elimAll {b : Elem (prop (extend A))}
    (ht : Realizes t (el (pi A.raw q) (all A b)) (proofVal _ _))
    (hx : Realizes x A u) :
    Realizes (Kernel.app t x) (el (inst q x) (fun ρ => b ⟨ρ,u ρ⟩)) (proofVal _ _) := by
  intro ρ σ w
  rw [sub_app]
  exact (ht ρ σ w).2 (u ρ) _ (hx ρ σ w)

theorem Realizes.convert {B : Ty Γ} {v : Elem B}
    (h : Realizes t A u)
    (eq : ∀ ρ, A.rel ρ (u ρ) = B.rel ρ (v ρ)) : Realizes t B v := by
  intro ρ σ w
  rw [← eq]
  exact h ρ σ w

-- This proposition quantifies over *all* candidates, including bottom.
def absurdType := pi (sort .prop) (var 0)

def absurdVal (G : Ctx r) : Elem (prop G) :=
  all (prop G) (fun w => w.2)

theorem absurd_wellformed (ok : Stable r) (G : Ctx r) :
    Realizes absurdType (prop G) (absurdVal G) :=
  Realizes.forallProp ok (Normal.sort G .prop) (Realizes.here (prop G))

theorem no_absurd (e : Registry) (δ : String → Option Term)
    (closed : ∀ {f t}, δ f = some t → inScope 0 t)
    (strings : StrOp → List Input → Option Output)
    (scope : inScope 0 t)
    (h : Realizes t (el absurdType (absurdVal (empty (e.rules δ strings)))) (proofVal _ _)) :
    False := by
  let s := e.rules δ strings
  have a := h () var rfl
  rw [subst_id] at a
  -- The realizer for the semantic argument need only normalize. It need
  -- not itself be a proof of the proposition represented by that argument.
  have arg : SN s (sort .prop) := passive_sn trivial (by simp)
  have bad : (Candidate.bottom s).mem (app t (sort .prop)) :=
    a.2 (Candidate.bottom s) _ arg
  exact bottom_uninhabited e δ closed strings
    (scope_app.mpr ⟨scope,by simp [sort,inScope]⟩) bad

end Tautic.Kernel.Model
