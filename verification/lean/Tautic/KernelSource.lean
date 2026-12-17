import Tautic.KernelBuiltinLift
import Tautic.KernelPackage
import Tautic.KernelEquality
import Tautic.KernelRawCheck

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

-- A term in the package signature and a template retaining all original
-- lets. The proof certifies the relation before concrete linking.
structure View where
  term : Tm
  template : Term
  version : Version term template

def localVar (i : Nat) : View := ⟨.var i,.var i,.var i⟩
def search (size : Nat) (σ : Kernel.Sub) (x : Term) :=
  (List.range size).find? fun k => σ k == x

def view (size : Nat) (σ : Kernel.Sub) : Nat → Nat → Term → Option View
  | 0, _, _ => none
  | _+1, d, .var i => if i < d then some (localVar i) else none
  | _+1, _, .node (.sort i) [] => some ⟨.sort i,Kernel.sort i,.sort i⟩
  | n+1, d, .node .pi [(0,a),(1,b)] => do
    let p ← view size σ n d a
    let q ← view size σ n (d+1) b
    return ⟨.pi p.term q.term,Kernel.pi p.template q.template,.pi p.version q.version⟩
  | n+1, d, .node .lam [(0,a),(1,b)] =>
    match search size σ (Kernel.lam a b) with
    | some k => some (localVar (k+d))
    | none => do
      let p ← view size σ n d a
      let q ← view size σ n (d+1) b
      return ⟨.lam p.term q.term,Kernel.lam p.template q.template,.lam p.version q.version⟩
  | n+1, d, .node .app [(0,f),(0,x)] => do
    let p ← view size σ n d f
    let q ← view size σ n d x
    return ⟨.app p.term q.term,Kernel.app p.template q.template,.app p.version q.version⟩
  | n+1, d, .node .letE [(0,a),(0,x),(1,b)] => do
    let p ← view size σ n d a
    let q ← view size σ n d x
    let l ← view size σ n (d+1) b
    -- Typecheck the instantiated body. A let-bound type can itself be
    -- used in conversion. The outer application still checks the value.
    return ⟨.app (.lam p.term (wk (inst l.term q.term))) q.term,
      Kernel.letE p.template q.template l.template,.bind p.version q.version l.version⟩
  | _+1, d, t => (search size σ t).map (fun k => localVar (k+d))

structure Image (σ : Kernel.Sub) (t : Term) extends View where
  closed : inScope 0 t
  linked : ∀ r, Kernel.Steps r (subst σ template) t

def capture (Γ : Ctx) (σ : Kernel.Sub) (n : Nat) (x : Term) : Option (Image σ x) := do
  let y := Kernel.Builtin.expand n x
  let v ← view Γ.length σ n 0 y
  if c : scopedAt 0 x then
    if e : subst σ v.template == y then
      some ⟨v,(scopedAt_iff _ _).mp c,fun r => by rw [eq_of_beq e]; exact Kernel.Builtin.expand_steps r n x⟩
    else none
  else none

structure Accepted (Γ : Ctx) (σ : Kernel.Sub) (n : Nat) (t a : Term) where
  expr : Image σ t
  ty : Image σ a
  typed : Cumulative.check n Γ expr.term ty.term

def inspect (Γ : Ctx) (σ : Kernel.Sub) (n : Nat) (t a : Term) :
    Option (Accepted Γ σ n t a) := do
  let p ← capture Γ σ n t
  let q ← capture Γ σ n a
  if h : Cumulative.check n Γ p.term q.term then some ⟨p,q,h⟩ else none

def check (Γ : Ctx) (σ : Kernel.Sub) (n : Nat) (t a : Term) :=
  (inspect Γ σ n t a).isSome

theorem sound (ok : Stable r) (P : Package r) (h : check P.ctx P.values n t a) :
    inScope 0 t ∧ inScope 0 a ∧ SN r t ∧ SN r a := by
  obtain ⟨c,_⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨E,_⟩ := P.cert
  have h := P.checked c.typed
  obtain ⟨_,q⟩ := h.formed
  refine ⟨c.expr.closed,c.ty.closed,?_,?_⟩
  · apply Kernel.sn_steps _ (c.expr.linked r)
    exact (Version.computes ok h.term c.expr.version E.ready E.fit).normal
  · apply Kernel.sn_steps _ (c.ty.linked r)
    exact (Version.computes ok q c.ty.version E.ready E.fit).normal

theorem consistent {reg : Kernel.Registry} {δ str i}
    (closed : ∀ {f z}, δ f = some z → inScope 0 z) (P : Package (reg.rules δ str))
    (resolve : search P.ctx.length P.values (Kernel.ind "False") = some i)
    (bot : P.slots i = some (Kernel.Data.candidate _ Kernel.Data.empty)) (n t) :
    check P.ctx P.values n t (Kernel.ind "False") = false := by
  cases n with
  | zero => simp [check,inspect,capture,view,Kernel.Builtin.expand]
  | succ n =>
    have lookup : view P.ctx.length P.values (n+1) 0 (Kernel.ind "False") =
        some (localVar i) := by
      unfold Kernel.ind at *
      simp [view,resolve]
    unfold check inspect
    cases capture P.ctx P.values (n+1) t with
    | none => rfl
    | some p =>
      simp only [capture,show Kernel.Builtin.expand (n+1) (Kernel.ind "False") = Kernel.ind "False" from rfl,lookup,Option.bind_eq_bind,Option.bind_some]
      split
      · split
        · simp [localVar,P.consistent (reg := reg) (@closed) bot]
        · rfl
      · rfl

end Tautic.Dependent.Link.Source
