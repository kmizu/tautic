import Tautic.KernelSizedRaw
import Tautic.KernelInlineCheck

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

namespace Dynamic
open Kernel.Sized
variable {S : Schema} {H K : Header} {i : Nat}


def translate (i : Nat) : Ty → Tm
  | .data _ => .var i
  | .int => .var (i+1)
  | .str => .var (i+2)
  | .arr a b => .pi (translate i a) (wk (translate i b))

def start (S : Schema) : Header :=
  ⟨[.sort (.type 0),.sort (.type 0),.sort (.type 0),.sort (.type 0),.sort .prop],
    Kernel.Model.push (Kernel.Model.push (Kernel.Model.push (Kernel.Model.push (Kernel.Model.push
      Term.var bot) (Kernel.ind "Bool")) Kernel.strTy) Kernel.intTy) (Kernel.ind S.name)⟩

structure Slots (S : Schema) (i : Nat) (P : Package r) : Prop where
  data : P.slots i = some (Kernel.Data.candidate r (S.data r))
  int : P.slots (i+1) = some (Kernel.Candidate.top r)
  str : P.slots (i+2) = some (Kernel.Candidate.top r)
  bool : P.slots (i+3) = some (Kernel.Candidate.top r)
  empty : P.slots (i+4) = some (Kernel.Data.candidate r Kernel.Data.empty)
  anchor : search P.ctx.length P.values bot = some (i+4)

def Frame (r : Rules) (S : Schema) (i : Nat) (H : Header) :=
  ∃ P : Package r, Slots S i P ∧ H = header P

theorem Frame.certified (h : Frame r S i H) : Certified r H := by
  obtain ⟨P,s,e⟩ := h
  exact ⟨P,⟨_,s.anchor,s.empty⟩,e⟩

theorem Slots.type {P : Package r} (h : Slots S i P) (a : Ty) :
    P.Represents (translate i a) (unbounded r (S.data r) a) := by
  induction a with
  | int => exact .ref h.int
  | str => exact .ref h.str
  | data => exact .ref h.data
  | arr a b l m => exact .arrow l m

theorem shift {j} (p : search n σ bot = some j) (e : (t == bot) = false) :
    search (n+1) (Kernel.Model.push σ t) bot = some (j+1) := by
  rw [search,List.range_succ_eq_map,List.find?_cons]
  have g : (Kernel.Model.push σ t 0 == bot) = false := e
  simp only [g,List.find?_map]
  exact congrArg (Option.map Nat.succ) p

theorem initial (r) (e : S.name ≠ "False") : Frame r S 0 (start S) := by
  let E := (Package.empty r).addType .prop (Kernel.Data.candidate r Kernel.Data.empty)
    bot (Kernel.passive_sn trivial (by simp)) (by simp [bot,Kernel.ind,inScope])
  let B := E.addType (.type 0) (Kernel.Candidate.top r) (Kernel.ind "Bool")
    (raw_sn "Bool" (.data .any)) (raw_closed "Bool" (.data .any))
  let V := B.addType (.type 0) (Kernel.Candidate.top r) Kernel.strTy
    (raw_sn S.name .str) (raw_closed S.name .str)
  let W := V.addType (.type 0) (Kernel.Candidate.top r) Kernel.intTy
    (raw_sn S.name .int) (raw_closed S.name .int)
  let P := W.addType (.type 0) (Kernel.Data.candidate r (S.data r)) (Kernel.ind S.name)
    (raw_sn S.name (.data .any)) (raw_closed S.name (.data .any))
  refine ⟨P,⟨rfl,rfl,rfl,rfl,rfl,?_⟩,rfl⟩
  apply shift (σ := W.values) (t := Kernel.ind S.name) (n := 4) (j := 3) (by rfl)
  simp [Kernel.ind,bot,e]

def insert (H : Header) (i : Nat) (t : Term) (a : Ty) : Header :=
  ⟨translate i a :: H.types,Kernel.Model.push H.values t⟩

theorem extend (h : Frame r S i H) (ok : Stable r) (ar : r.parameters S.name = some 0)
    (q : Entry S t) (cl : scopedAt 0 t) (e : (t == bot) = false) :
    Frame r S (i+1) (insert H i t q.val) := by
  obtain ⟨P,s,rfl⟩ := h
  let Q := P.add _ _ (s.type q.val) (q.property ok ar) ((scopedAt_iff _ _).mp cl)
  exact ⟨Q,⟨s.data,s.int,s.str,s.bool,s.empty,shift s.anchor e⟩,rfl⟩

end Dynamic


end Tautic.Dependent.Link.Source
