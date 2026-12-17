import Tautic.KernelFamilyProgram
import Tautic.KernelVectorModule

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}

open Kernel (Data DataSpec Model.arrow)
open Kernel.Positive Kernel.Native
variable {M : Interpretation r} {s c : Signature} {ps xs : Kernel.Terms}

variable {D : Description} {name : String} {args prefix_ : List Signature}

open Source
variable {C L : Context} {F : Kernel.Family} {q : Kernel.CtorEntry}

namespace Tests
open Kernel.NatExample Kernel.Vectors Kernel.Term
open Kernel (app pi lam ind ctor sort intTy)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def numbers : Kernel.Family :=
  ⟨"N",[],[],.type 0,[⟨"Z",[],[],[]⟩,⟨"S",[nat],[],[false]⟩],false⟩
def vectors : Kernel.Family :=
  ⟨"V",[],[nat],.type 0,[⟨"Nil",[],[zero],[]⟩,
    ⟨"Cons",[nat,intTy,vec (var 1)],[succ (var 2)],[false,false,false]⟩],false⟩
def prepend := lam nat (lam intTy (lam (vec (var 1)) (cons (var 2) (var 1) (var 0))))
def packed : Kernel.Family :=
  ⟨"Pack",[nat,vec (var 0)],[],.type 0,[⟨"Mk",[vec (var 1)],[],[false]⟩],false⟩
def negative : Kernel.Family :=
  ⟨"Bad",[],[],.type 0,[⟨"Fold",[pi (ind "Bad") nat],[],[false]⟩],false⟩
def invalid : Kernel.Family :=
  {vectors with constructors := [⟨"Nil",[],[intTy],[]⟩]}

theorem accepted : Inductive.check 48 [numbers,vectors] [] prepend Vector.consTy := by decide +kernel
theorem dependent_parameters : Inductive.check 48 [numbers,vectors,packed] []
    (Kernel.apps (ctor "Pack" "Mk") [zero,nil,nil]) (Kernel.apps (ind "Pack") [zero,nil]) := by
  decide +kernel
theorem wrong_length : Inductive.check 48 [numbers,vectors] [] nil (vec (succ zero)) = false := by
  decide +kernel
theorem bad_order : (families 48 2 scalars [vectors,numbers]).isSome = false := by decide +kernel
theorem bad_index : (families 48 2 scalars [numbers,invalid]).isSome = false := by decide +kernel
theorem bad_field : (families 48 2 scalars [numbers,negative]).isSome = false := by decide +kernel

end Tests

end Tautic.Dependent.Link.Inductive
