import Tautic.KernelSizedFamily
import Tautic.KernelFamilyModules
import Tautic.KernelVectorUniform

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}

open Source
variable {M : Interpretation r} {s : Signature}

namespace Vector
open Kernel.NatExample Kernel.Vectors Kernel.Term
open Kernel (app pi lam ctor intTy sort)


def model (r : Rules) : Interpretation r
  | 0 => N r
  | 1 => V r
  | _ => .top r

def natSig := Signature.atom 0
def vecSig := Signature.atom 1
def intSig := Signature.atom 2
def consTy := pi nat (pi intTy (pi (vec (var 1)) (vec (succ (var 2)))))
def buildTy := Kernel.NaturalRec.recType buildMotive

def declarations : List Item := [
  .int 2,
  .family 0 "N" (sort (.type 0)),
  .value zero nat natSig,
  .value (ctor "N" "S") ty (.arrow natSig natSig),
  .family 1 "V" (pi nat (sort (.type 0))),
  .value nil (vec zero) vecSig,
  .value (ctor "V" "Cons") consTy (.arrow natSig (.arrow intSig (.arrow vecSig vecSig))),
  .value build buildTy (.arrow natSig vecSig),
  .value size sizeTy (.arrow natSig (.arrow vecSig natSig))]

theorem interpreted (ok : Stable r) (n : r.parameters "N" = some 0)
    (v : r.parameters "V" = some 0) :
    ∀ i ∈ declarations, Item.real (model r) i := by
  simp only [declarations,List.forall_mem_cons,Item.real]
  refine ⟨rfl,trivial,zero_mem,fun _ h => succ_mem h,trivial,empty_data,?_,
    build_data ok n,size_data ok v,by simp⟩
  exact fun _ h _ a _ b => cons_data ((N r).sn h) a b

def useSize := lam nat (lam (vec (var 0)) (app (app size (var 1)) (var 0)))
def mapLength := lam nat (roundTrip (var 0))
def predTy := pi nat (pi (vec (var 0)) (sort .prop))
def atBuild := app (app (var 1) (var 0)) (app build (var 0))
def goal := pi predTy (pi nat (pi atBuild (Kernel.rename Nat.succ atBuild)))
def proof := lam predTy (lam nat (lam atBuild (var 0)))
def wrong := pi nat (vec (succ (var 0)))

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem linked : (assemble 48 start declarations).isSome := by decide +kernel

theorem construction : program 48 declarations [] build (pi nat (vec (var 0))) := by decide +kernel
theorem mismatch : program 48 declarations [] build wrong = false := by decide +kernel
theorem count : program 48 declarations [] useSize sizeTy := by decide +kernel
theorem composition : program 48 declarations [] mapLength ty := by decide +kernel
theorem predicate : program 48 declarations [] proof goal := by decide +kernel

def registry : Kernel.Registry :=
  ⟨fun name =>
    if name == "V" then
      some ⟨"V",[],[nat],.type 0,[⟨"Nil",[],[zero],[]⟩,
        ⟨"Cons",[nat,intTy,vec (var 1)],[succ (var 2)],[false,false,false]⟩],false⟩
    else (Kernel.Sized.database ⟨"N",[],[],.type 0,[⟨"Z",[],[],[]⟩,⟨"S",[nat],[],[false]⟩],false⟩).inductives name,none⟩

variable {ds : List Decl} {z type_ : Term}
  {strings : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}

theorem total (p : program n declarations ds z type_) :
    let r := rules registry strings ds
    (∀ i ∈ declarations, Item.normal r i) ∧ (∀ d ∈ ds, Total r d) ∧
    SN r z ∧ SN r type_ ∧ type_ ≠ bot :=
  program_sound (model _) (fun ok => interpreted ok rfl rfl) p

theorem consistent (n ds t) : program n declarations ds t bot = false := by
  cases h : program n declarations ds t bot with
  | false => rfl
  | true => exact False.elim ((total (strings := fun _ _ => none) h).2.2.2.2 rfl)

theorem proof_normal :
    SN (rules registry strings []) proof ∧ SN (rules registry strings []) goal :=
  ⟨(total predicate).2.2.1,(total predicate).2.2.2.1⟩

end Vector

end Tautic.Dependent.Link.Inductive
