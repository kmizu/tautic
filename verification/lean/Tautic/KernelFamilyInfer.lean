import Tautic.KernelUniformKind

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}


-- A cell records the family number and the number of type arguments
-- (parameters and indices). A term binder occupies a position too.
abbrev Table := List (Option (Nat × Nat))
abbrev Interpretation (r : Rules) := Nat → Candidate r

def Tracks (r : Rules) (M : Interpretation r) (T : Table) (W : World) :=
  ∀ i id k, T[i]? = some (some (id,k)) → Produces r (M id) k (W i).a (W i).x (W i).v

variable {M : Interpretation r} {T : Table}

theorem Tracks.up (h : Tracks r M T W) (b x u) :
    Tracks r M (none :: T) (shift W b x u) := by
  intro i id k e
  cases i with
  | zero => cases e
  | succ i => exact h i id k e

theorem Tracks.add {b x v} (h : Tracks r M T W) (p : Produces r (M id) k b x v) :
    Tracks r M (some (id,k) :: T) (shift W b x v) := by
  intro i j l e
  cases i with
  | zero => cases e; exact p
  | succ i => exact h i j l e

structure Found (T : Table) (Γ : Ctx) (t : Tm) where
  ty : Tm
  id : Nat
  arity : Nat
  formed : Valid Γ → Formed Γ ty
  indexed : ∀ {r W} {M : Interpretation r}, Valid Γ → Ready r Γ W → Tracks r M T W →
    IndexedAt r W t ty arity (M id)

theorem checked (g : Valid Γ) (p : Cumulative.check n Γ x a) : Full Γ x a := by
  unfold Cumulative.check at p
  cases e : Cumulative.infer n Γ x with
  | none => simp [e] at p
  | some v =>
    rw [e] at p
    exact ((Cumulative.castTo (Cumulative.infer n) n v.property a).get p).down g |>.term

def more (n : Nat) (p : Found T Γ f) (x : Tm) : Option (Found T Γ (.app f x)) :=
  match h : p.ty, e : p.arity with
  | .pi a b, k+1 =>
    if m : Cumulative.check n Γ x a then
      some ⟨inst b x,p.id,k,by
        intro g
        have y := p.formed g
        rw [h] at y
        obtain ⟨_,q⟩ := y
        obtain ⟨j,z⟩ := q.prod.2
        exact ⟨j,z.applyArg (checked g m)⟩,by
        intro r W M g w l
        have y := p.formed g
        have t := p.indexed g w l
        rw [h] at y
        rw [h,e] at t
        obtain ⟨_,q⟩ := y
        exact t.apply w q.prod.1 q.prod.2 (checked g m)⟩
    else none
  | _, _ => none

def lookup (T : Table) (Γ : Ctx) : Nat → (t : Tm) → Option (Found T Γ t)
  | 0, _ => none
  | _+1, .var i => do
    let v ← Checker.lookup Γ i
    match e : T[i]? with
    | some (some (id,k)) =>
      return ⟨v.val,id,k,fun g => g v.property,by
        intro r W M _ p q
        have w := p.typed v.property
        unfold IndexedAt
        rw [meaning_var,show meaning W v.val = (W i).a from w.symm]
        exact ⟨_,fun _ _ k => k.real i,q i id k e⟩⟩
    | _ => none
  | n+1, .app f x => do more n (← lookup T Γ n f) x
  | _, _ => none

inductive Signature where
  | erased
  | atom (id : Nat)
  | arrow (dom cod : Signature)
  deriving DecidableEq, Repr

def Signature.denote (M : Interpretation r) : Signature → Candidate r
  | .erased => .top r
  | .atom id => M id
  | .arrow a b => Kernel.Model.arrow (denote M a) (denote M b)

structure ReadType (T : Table) (Γ : Ctx) (t : Tm) where
  sig : Signature
  formed : Valid Γ → Formed Γ t
  uniform : ∀ {r W} {M : Interpretation r}, Valid Γ → Ready r Γ W → Tracks r M T W →
    Constant r W t (sig.denote M)

def finish (n : Nat) (p : Found T Γ t) : Option (ReadType T Γ t) :=
  match h : p.ty, e : p.arity with
  | .sort i, 0 =>
    if chk : Cumulative.check n Γ t (.sort i) then
      some ⟨.atom p.id,fun g => ⟨i,checked g chk⟩,by
        intro r W M g w m
        have q := p.indexed g w m
        rw [h,e] at q
        exact q.zero⟩
    else none
  | _, _ => none

def read : Nat → (T : Table) → (Γ : Ctx) → (t : Tm) → Option (ReadType T Γ t)
  | 0, _, _, _ => none
  | _+1, _, _, .sort i => some ⟨.erased,fun _ => ⟨_,.sort⟩,by
      intro r W M _ _ _
      exact ⟨_,⟨_,eval_sort r W i⟩,fun x v _ => decode_sort _ _ x v⟩⟩
  | n+1, T, Γ, .pi a b => do
    let p ← read n T Γ a
    let q ← read n (none :: T) (a :: Γ) b
    return ⟨.arrow p.sig q.sig,by
      intro g
      obtain ⟨_,d⟩ := p.formed g
      obtain ⟨_,e⟩ := q.formed (g.extend (p.formed g))
      exact ⟨_,.pi d e⟩,by
      intro r W M g w l
      have u : Valid (a::Γ) := g.extend (p.formed g)
      exact Constant.arrow w (q.formed u) (p.uniform g w l)
        (fun _ _ h => q.uniform u (w.up h) (l.up _ _ _))⟩
  | n+1, T, Γ, t => do finish (n+1) (← lookup T Γ (n+1) t)

end Tautic.Dependent.Link.Inductive
