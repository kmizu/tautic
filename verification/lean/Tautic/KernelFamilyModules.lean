import Tautic.KernelTelescope

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}

open Source
variable {M : Interpretation r} {s : Signature}


-- Family declarations, constructors and structural functions can be
-- interleaved. The type of each member is checked in the preceding context.
inductive Item where
  | int (id : Nat)
  | str (id : Nat)
  | family (id : Nat) (name : String) (decl : Term)
  | value (term ty : Term) (sig : Signature)
  deriving Repr

def Item.real (M : Interpretation r) : Item → Prop
  | .int id | .str id => M id = Candidate.top r
  | .family .. => True
  | .value t _ a => (a.denote M).mem t

def Item.normal (r : Rules) : Item → Prop
  | .int _ => SN r Kernel.intTy
  | .str _ => SN r Kernel.strTy
  | .family _ name decl => SN r (Kernel.ind name) ∧ SN r decl
  | .value z ty _ => SN r z ∧ SN r ty

def addItem (n : Nat) (C : Context) : Item → Option Context
  | .int id => some (scalar C id Kernel.intTy)
  | .str id => some (scalar C id Kernel.strTy)
  | .family id name decl => register n C id name decl
  | .value z ty s => attach n C z ty s

def assemble (n : Nat) : Context → List Item → Option Context
  | C, [] => some C
  | C, i::is => (addItem n C i).bind fun L => assemble n L is

variable {C L : Context} {it : Item} {items : List Item} {ds : List Decl}
  {reg : Kernel.Registry} {strings : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}
  {z ty : Term}

theorem addItem_sound (ok : Stable r) (h : ValidCtx r M C) (m : it.real M)
    (p : addItem n C it = some L) : ValidCtx r M L ∧ it.normal r := by
  cases it with
  | int => cases p; exact ⟨import_scalar h (.inl rfl),Kernel.passive_sn trivial (by simp)⟩
  | str => cases p; exact ⟨import_scalar h (.inr rfl),Kernel.passive_sn trivial (by simp)⟩
  | family =>
    obtain ⟨l,s⟩ := import_family ok h p
    exact ⟨l,Kernel.passive_sn trivial (by simp),s⟩
  | value => exact import_value ok h m p

theorem assemble_sound (ok : Stable r) (h : ValidCtx r M C) (m : ∀ i ∈ items, Item.real M i)
    (p : assemble n C items = some L) : ValidCtx r M L ∧ ∀ i ∈ items, Item.normal r i := by
  induction items generalizing C with
  | nil => cases p; exact ⟨h,by simp⟩
  | cons i is ih =>
    obtain ⟨D,u,v⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨m,k⟩ := List.forall_mem_cons.mp m
    obtain ⟨e,a⟩ := addItem_sound ok h m u
    obtain ⟨b,c⟩ := ih e k v
    exact ⟨b,List.forall_mem_cons.mpr ⟨a,c⟩⟩

def program (n : Nat) (items : List Item) (ds : List Decl) (z ty : Term) :=
  (assemble n start items).any fun C => Source.verify C.toHeader n ds z ty

theorem program_sound (M : Interpretation (rules reg strings ds))
    (m : Stable (rules reg strings ds) → ∀ i ∈ items, Item.real M i)
    (p : program n items ds z ty) :
    let r := rules reg strings ds
    (∀ i ∈ items, Item.normal r i) ∧ (∀ d ∈ ds, Total r d) ∧
    SN r z ∧ SN r ty ∧ ty ≠ bot := by
  unfold program at p
  cases e : assemble n start items with
  | none => simp [e] at p
  | some L =>
    rw [e,Option.any_some] at p
    have lib := safe_library (Bool.and_eq_true_iff.mp p).1
    have ok := reg.stable (Kernel.eager (library ds)) (fun x => lib.closed_body x) strings
    obtain ⟨u,k⟩ := assemble_sound ok (init M) (m ok) e
    exact ⟨k,verified (fun _ => u.certified) p⟩

end Tautic.Dependent.Link.Inductive
