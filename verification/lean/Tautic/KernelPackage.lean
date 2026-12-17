import Tautic.KernelLink
import Tautic.KernelDefinitions

namespace Tautic.Dependent.Link
open Sem
open Quasi
open Kernel (Rules Candidate)

noncomputable section
open Classical

open Kernel (Term SN Stable subst inScope)
open Kernel.Embed (raw)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK}

abbrev Slots (r : Rules) := Nat → Option (Candidate r)

def put {r} (c : Option (Candidate r)) (s : Slots r) : Slots r
  | 0 => c
  | i+1 => s i

-- Candidates and witnesses are used by the metatheory. Typechecking
-- reads only the telescope, and linking reads only the substitution.
structure Package (r : Rules) where
  ctx : Ctx
  values : Kernel.Sub
  slots : Slots r
  cert : ∃ E : WorldAt r ctx values, ∀ n A, slots n = some A → Uniform E (.var n) A

namespace Package
variable {P : Package r} {A B : Candidate r} {z : Term} {n : Nat} {i : Nat}

def empty (r) : Package r :=
  ⟨[],Term.var,fun _ => none,⟨start r,by intro i A e; contradiction⟩⟩

theorem prev {E : WorldAt r Γ σ} {F : WorldAt r (a :: Γ) (Kernel.Model.push σ z)}
    {s : Slots r} {atom : Option (Candidate r)} {y : Code}
    (h : ∀ i C, s i = some C → Uniform E (.var i) C)
    (e : F.W = shift E.W (meaning E.W a) y v)
    (k : ∀ C, atom = some C → Uniform F (.var 0) C) :
    ∀ i C, put atom s i = some C → Uniform F (.var i) C := by
  intro i C m
  cases i with
  | zero => exact k C m
  | succ i => exact (h i C m).weaken e

def addType (P : Package r) (i : SortK) (A : Candidate r) (z : Term)
    (sn : SN r z) (cl : inScope 0 z) : Package r where
  ctx := .sort i :: P.ctx
  values := Kernel.Model.push P.values z
  slots := put (some A) P.slots
  cert := by
    obtain ⟨E,h⟩ := P.cert
    obtain ⟨F,k,y,v,e⟩ := extend_type E A i sn cl
    refine ⟨F,prev h e ?_⟩
    intro C l
    cases l
    exact k

inductive Represents (P : Package r) : Tm → Candidate r → Prop where
  | ref {n A} : P.slots n = some A → Represents P (.var n) A
  | arrow {a b A B} : Represents P a A → Represents P b B →
      Represents P (.pi a (wk b)) (Kernel.Model.arrow A B)

theorem Represents.sound {E : WorldAt r P.ctx P.values}
    (p : Represents P a A) (h : ∀ i C, P.slots i = some C → Uniform E (.var i) C) :
    Uniform E a A := by
  induction p with
  | ref m => exact h _ _ m
  | arrow _ _ i j => exact i.arrow j

def add (P : Package r) (a : Tm) (z : Term) {A} (ty : Represents P a A)
    (mem : A.mem z) (cl : inScope 0 z) : Package r where
  ctx := a :: P.ctx
  values := Kernel.Model.push P.values z
  slots := put none P.slots
  cert := by
    obtain ⟨E,h⟩ := P.cert
    obtain ⟨F,y,v,e⟩ := (ty.sound h).attach mem cl
    exact ⟨F,prev h e (by intro C l; contradiction)⟩

theorem checked (P : Package r) (p : Cumulative.check n P.ctx t a) :
    Cumulative.HasType P.ctx t a := by
  obtain ⟨E,_⟩ := P.cert
  unfold Cumulative.check at p
  cases h : Cumulative.infer n P.ctx t with
  | none => simp [h] at p
  | some v =>
    rw [h] at p
    exact ((Cumulative.castTo (Cumulative.infer n) n v.property a).get p).down E.valid

def link (P : Package r) (t : Tm) := subst P.values (raw t)

theorem sound (P : Package r) (ok : Stable r) (h : Cumulative.check n P.ctx t a) :
    inScope 0 (P.link t) ∧ SN r (P.link t) ∧ SN r (P.link a) := by
  obtain ⟨E,_⟩ := P.cert
  have k := P.checked h
  exact ⟨E.scope k.term,E.checked ok h⟩

theorem expands (P : Package r) (ok : Stable r) (h : Cumulative.check n P.ctx t a)
    (s : Kernel.Steps r (P.link t) z) : SN r z :=
  Kernel.sn_steps (P.sound ok h).2.1 s

theorem consistent {reg : Kernel.Registry} {δ str}
    (closed : ∀ {f z}, δ f = some z → inScope 0 z)
    (P : Package (reg.rules δ str)) (bot : P.slots i = some (Kernel.Data.candidate _ Kernel.Data.empty))
    (n t) : Cumulative.check n P.ctx t (.var i) = false := by
  cases e : Cumulative.check n P.ctx t (.var i) with
  | false => rfl
  | true =>
    obtain ⟨_,h⟩ := P.cert
    exact False.elim ((h _ _ bot).consistent (reg := reg) (@closed) (P.checked e).term)

-- A checked definition may have any dependent type. Its implementation
-- can be a reduct of the expanded body, or a named constant unfolding to it.
def defineVersion (P : Package r) (ok : Stable r) (a t : Tm) {src} (ver : Version t src) (n : Nat)
    (check : Cumulative.check n P.ctx t a) (z : Term) (cl : inScope 0 z)
    (body : Kernel.Steps r (subst P.values src) z ∨
      ∃ f b, z = Kernel.const f ∧ r.unfoldDef f = some b ∧ Kernel.Steps r (subst P.values src) b) :
    Package r where
  ctx := a :: P.ctx
  values := Kernel.Model.push P.values z
  slots := put none P.slots
  cert := by
    obtain ⟨E,h⟩ := P.cert
    have p := P.checked check
    obtain ⟨_,_,v,l,m⟩ := Version.computes ok p.term ver E.ready E.fit
    have k : ∀ C : Candidate r, C.mem (subst P.values src) → C.mem z := by
      intro C q
      rcases body with s | ⟨_,_,rfl,e,s⟩
      · exact C.steps q s
      · exact C.delta e (C.steps q s)
    let F := E.add p.formed l (v.good E.ready) (k _ m) cl
    exact ⟨F,prev h (y := meaning E.W t) (v := _) rfl (by intro C l; contradiction)⟩

def define (P : Package r) (ok : Stable r) (a t : Tm) (n : Nat)
    (check : Cumulative.check n P.ctx t a) (z : Term) (cl : inScope 0 z)
    (body : Kernel.Steps r (P.link t) z ∨
      ∃ f b, z = Kernel.const f ∧ r.unfoldDef f = some b ∧ Kernel.Steps r (P.link t) b) :
    Package r :=
  P.defineVersion ok a t (.direct t) n check z cl body

end Package

end
end Tautic.Dependent.Link
