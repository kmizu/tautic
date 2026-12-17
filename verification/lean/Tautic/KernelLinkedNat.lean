import Tautic.KernelCurried
import Tautic.KernelNat

namespace Tautic.Dependent.Link.Naturals
open Kernel (Rules Candidate SN Stable)
open Kernel.NatExample
open Kernel.Term

variable {r : Rules}

abbrev N (r) := Kernel.Data.candidate r spec

def base (r) :=
  ((Package.empty r).addType .prop (Kernel.Data.candidate r Kernel.Data.empty)
    (Kernel.ind "False") (Kernel.passive_sn trivial (by simp)) (by simp [Kernel.ind,Kernel.inScope])).addType
      (.type 0) (N r) nat nat_sn (by simp [nat,Kernel.ind,Kernel.inScope])

def zenv (r) := (base r).add (.var 0) zero (A := N r) (.ref rfl) zero_mem
  (by simp [zero,Kernel.ctor,Kernel.inScope])

def funTy (n : Nat) : Tm := .pi (.var n) (.var (n+1))

theorem unary {P : Package r} {i} (h : P.slots i = some (N r)) :
    P.Represents (funTy i) (Kernel.Model.arrow (N r) (N r)) :=
  Package.Represents.arrow (b := .var i) (.ref h) (.ref h)

def senv (r) := (zenv r).add (funTy 1) (Kernel.ctor "N" "S")
  (A := Kernel.Model.arrow (N r) (N r)) (unary rfl) (fun _ h => succ_mem h)
  (by simp [Kernel.ctor,Kernel.inScope])

def fixEnv (ok : Stable r) (n : r.parameters "N" = some 0) :=
  (senv r).add (funTy 2) countdown (A := Kernel.Model.arrow (N r) (N r))
    (unary rfl) (fun _ h => countdown_mem ok n h)
    (by simp [countdown,Kernel.fix,ty,Kernel.pi,nat,body,Kernel.lam,split,Kernel.casesOn,branches,arms,
      zero,Kernel.ctor,motive,Kernel.ind,Kernel.app,Kernel.plain,Kernel.bindOne,Kernel.inScope])

theorem alternate_closed (j) : Kernel.inScope 0 (alternate j) := by
  rw [alternate,Kernel.scope_group]
  simp [defs,ty,Kernel.pi,nat,body,Kernel.lam,split,Kernel.casesOn,branches,arms,zero,Kernel.ctor,
    motive,Kernel.ind,Kernel.app,Kernel.plain,Kernel.bindOne,Kernel.inScope]

def env (ok : Stable r) (n : r.parameters "N" = some 0) :=
  let P := (fixEnv ok n).add (funTy 3) (alternate false)
    (A := Kernel.Model.arrow (N r) (N r)) (unary rfl)
    (fun _ h => alternate_mem ok n false h) (alternate_closed _)
  P.add (funTy 4) (alternate true) (A := Kernel.Model.arrow (N r) (N r))
    (unary rfl) (fun _ h => alternate_mem ok n true h) (alternate_closed _)

-- The same telescope is used at every registry that supplies the required
-- constructor arity. The shifted references are checked by Represents.
def context : Ctx :=
  [funTy 4,funTy 3,funTy 2,funTy 1,.var 0,.sort (.type 0),.sort .prop]

def values : Kernel.Sub :=
  Kernel.Model.push (Kernel.Model.push (Kernel.Model.push (Kernel.Model.push (Kernel.Model.push (Kernel.Model.push
    (Kernel.Model.push var (Kernel.ind "False")) nat) zero) (Kernel.ctor "N" "S")) countdown)
    (alternate false)) (alternate true)

theorem checked {m t a} (ok : Stable r) (n : r.parameters "N" = some 0)
    (p : Cumulative.check m context t a) :
    SN r (Kernel.subst values (Kernel.Embed.raw t)) ∧
    SN r (Kernel.subst values (Kernel.Embed.raw a)) :=
  ((env ok n).sound ok (t := t) (a := a) p).2

theorem consistent (e : Kernel.Registry) (δ : String → Option Kernel.Term)
    (cl : ∀ {f u}, δ f = some u → Kernel.inScope 0 u)
    (strings : Kernel.StrOp → List Kernel.Input → Option Kernel.Output)
    (n : e.params "N" = some 0) (m t) :
    Cumulative.check m context t (.var 6) = false :=
  (env (e.stable δ (@cl) strings) n).consistent (reg := e) (@cl) (i := 6) rfl m t

-- A higher-order consumer can duplicate the supplied recursion. The proof
-- quantifies over predicates on the resulting data.
def twice : Tm := .lam (funTy 5) (.lam (.var 6) (.app (.var 1) (.app (.var 1) (.var 0))))
def client : Tm := .app (.app twice (.var 0)) (.app (.var 3) (.app (.var 2) (.var 4)))
def indexTy : Tm := .pi (.var 5) (.sort .prop)
def goalAt : Tm := .app (.var 0) (wk client)
def theoremTerm : Tm := .lam indexTy (.lam goalAt (.var 0))
def theoremType : Tm := .pi indexTy (.pi goalAt (wk goalAt))

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem client_ok : Cumulative.check 48 context client (.var 5) := by decide +kernel
theorem theorem_ok : Cumulative.check 48 context theoremTerm theoremType := by decide +kernel

theorem total (ok : Stable r) (n : r.parameters "N" = some 0) :
    SN r (Kernel.subst values (Kernel.Embed.raw client)) ∧
    SN r (Kernel.subst values (Kernel.Embed.raw theoremType)) :=
  ⟨(checked ok n client_ok).1,(checked ok n theorem_ok).2⟩

end Tautic.Dependent.Link.Naturals
