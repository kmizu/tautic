import Tautic.CumulativeCheck
import Tautic.KernelSimulation
import Tautic.KernelDefinitions

namespace Tautic.Kernel
open Term Embed

mutual
  def scopedAt (d : Nat) : Term → Bool
    | .var i => i < d
    | .node _ cs => edgesScoped d cs
  def edgesScoped (d : Nat) : Edges → Bool
    | [] => true
    | h::cs => edgeScoped d h && edgesScoped d cs
  def edgeScoped (d : Nat) : Nat × Term → Bool
    | (k,t) => scopedAt (d+k) t
end

theorem edges_all (d cs) :
    edgesScoped d cs = cs.all (fun e => scopedAt (d+e.1) e.2) := by
  induction cs with
  | nil => rfl
  | cons e es ih => cases e; simp [edgesScoped,edgeScoped,ih]

theorem scopedAt_iff (d : Nat) (t : Term) : scopedAt d t ↔ inScope d t := by
  induction t using structural generalizing d with
  | v => simp [scopedAt,inScope]
  | n h cs ih =>
    rw [scopedAt,inScope,edges_all,List.all_eq_true]
    exact forall_congr' fun e => forall_congr' fun he => ih e he _

namespace RawCheck
open Dependent

abbrev Types := String → Option Tm
abbrev Image (r : Rules) (t : Term) := {u : Tm // Tr r t (raw u)}

def lower (r : Rules) (types : Types) : Nat → (t : Term) → Option (Image r t)
  | 0, _ => none
  | _+1, .var i => some ⟨.var i,.var i⟩
  | _+1, .node (.sort i) [] => some ⟨.sort i,.sort i⟩
  | _+1, .node (.ind "False") [] => some ⟨.pi CC.prop (.var 0),.empty⟩
  | n+1, .node .pi [(0,a),(1,b)] => do
    let p ← lower r types n a
    let q ← lower r types n b
    return ⟨.pi p.val q.val,.pi p.property q.property⟩
  | n+1, .node .lam [(0,a),(1,b)] => do
    let p ← lower r types n a
    let q ← lower r types n b
    return ⟨.lam p.val q.val,.lam p.property q.property⟩
  | n+1, .node .app [(0,f),(0,x)] => do
    let p ← lower r types n f
    let q ← lower r types n x
    return ⟨.app p.val q.val,.app p.property q.property⟩
  | n+1, .node .letE [(0,a),(0,x),(1,b)] => do
    let p ← lower r types n a
    let u ← lower r types n x
    let q ← lower r types n b
    return ⟨.app (.lam p.val q.val) u.val,.letE p.property u.property q.property⟩
  | n+1, .node (.cases "False" 0 []) [(0,m),(0,x)] => do
    let p ← lower r types n m
    let q ← lower r types n x
    return ⟨.app q.val (.app p.val q.val),.elim p.property q.property⟩
  | n+1, .node (.const f) [] =>
    match he : r.unfoldDef f with
    | none => none
    | some b => do
      let ty ← types f
      let p ← lower r types n b
      if ht : scopedAt 0 (raw ty) then
        if hb : scopedAt 0 (raw p.val) then
          return ⟨.app (.lam ty (.var 0)) p.val,
            .delta he ((scopedAt_iff _ _).mp ht) ((scopedAt_iff _ _).mp hb) p.property⟩
        else none
      else none
  | _, _ => none

def emptyFalse (e : Registry) : Bool :=
  match e.inductives "False" with
  | some ⟨"False",[],[],.prop,[],_⟩ => true
  | _ => false

def check (e : Registry) (r : Rules) (types : Types) (n : Nat) (t a : Term) :=
  emptyFalse e && scopedAt 0 t && scopedAt 0 a &&
  (lower r types n t).any fun p =>
    (lower r types n a).any fun q => Dependent.Cumulative.check n [] p.val q.val

variable {e : Registry} {r : Rules} {types : Types} {n : Nat} {t a : Term}

theorem normal (ok : Stable r) (h : check e r types n t a) : inScope 0 t ∧ SN r t := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨_,ht⟩,_⟩,c⟩ := h
  cases ht' : lower r types n t with
  | none => simp [ht'] at c
  | some p =>
    cases ha' : lower r types n a with
    | none => simp [ht',ha'] at c
    | some q =>
      have cert : Dependent.Cumulative.check n [] p.val q.val := by simpa [ht',ha'] using c
      exact ⟨(scopedAt_iff _ _).mp ht,p.property.reflect (Dependent.Cumulative.checked_normal ok cert).1⟩

theorem consistent (e r types n t) : check e r types n t (ind "False") = false := by
  unfold check
  cases n with
  | zero => simp [lower]
  | succ n =>
    cases lower r types (n+1) t <;> simp [ind,lower]
    intro _ _ _
    exact Dependent.Cumulative.consistent _ _

theorem policy {D : Definitions} (lib : Library D)
    {strings} (h : check e (e.rules (eager D) strings) types n t a) (ground) :
    Acc (fun u v => PolicyStep (e.rules (eager D) strings) D ground v u) t :=
  policy_normalization lib ground
    (normal (e.stable _ (fun q => lib.closed_body q) _) h).2

end RawCheck
namespace RawCheck.Tests

def env : Registry :=
  ⟨fun f => if f = "False" then some ⟨"False",[],[],.prop,[],true⟩ else none,none⟩
def bot := ind "False"
def p := sort .prop
def exFalso := lam p (lam bot (elimEmpty (lam bot (var 2)) (var 0)))
def goal := pi p (pi bot (var 1))
def defs : Definitions := fun f =>
  if f = "absurdElim" then some ⟨exFalso,true,false,true,2⟩ else none
def r : Rules := env.rules (eager defs) (fun _ _ => none)
def types : Types := fun _ => some (.pi CC.prop (.pi (.pi CC.prop (.var 0)) (.var 1)))
def alias := letE goal (const "absurdElim") (var 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem exFalso_ok : check env r types 32 exFalso goal := by decide +kernel
theorem constant_ok : check env r types 32 alias goal := by decide +kernel

theorem library : Library defs := by
  constructor
  · intro f d h
    simp [defs] at h
    obtain ⟨_,rfl⟩ := h; simp
  · intro f d h _
    simp [defs] at h
    obtain ⟨_,rfl⟩ := h
    simp [exFalso,lam,plain,bindOne,bot,p,elimEmpty,casesOn,ind,sort,inScope]

theorem alias_sn : SN r alias :=
  (normal (env.stable _ (fun h => library.closed_body h) _) constant_ok).2

end RawCheck.Tests

end Tautic.Kernel
