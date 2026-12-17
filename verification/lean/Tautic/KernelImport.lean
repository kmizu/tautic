import Tautic.KernelSource

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

structure Header where
  types : Ctx
  values : Kernel.Sub

def header (P : Package r) : Header := ⟨P.ctx,P.values⟩

def bot := Kernel.ind "False"

def Anchored (P : Package r) :=
  ∃ i, search P.ctx.length P.values bot = some i ∧
    P.slots i = some (Kernel.Data.candidate _ Kernel.Data.empty)

def Certified (r : Rules) (H : Header) :=
  ∃ P : Package r, Anchored P ∧ H = header P

structure Decl where
  name : String
  ty : Term
  value : Kernel.Definition

def library (ds : List Decl) : Kernel.Definitions :=
  fun f => (ds.find? (fun d => d.name == f)).map Decl.value

def prepare (ds : List Decl) : Bool :=
  (ds.map Decl.name).eraseDups.length == ds.length &&
    ds.all (fun d => !d.value.isPartial && scopedAt 0 d.value.body)

theorem safe_library {ds} (p : prepare ds) : Kernel.Library (library ds) := by
  have safe {f d} (e : library ds f = some d) : d.isPartial = false ∧ inScope 0 d.body := by
    obtain ⟨u,m,rfl⟩ := Option.map_eq_some_iff.mp e
    have mem := List.mem_of_find?_eq_some m
    have q := List.all_eq_true.mp (Bool.and_eq_true_iff.mp p).2 u mem
    simpa [scopedAt_iff] using q
  constructor
  · intro f d e h
    rw [(safe e).1] at h; contradiction
  · exact fun e _ => (safe e).2

def add (H : Header) (n : Nat) (δ : String → Option Term) (d : Decl) : Option Header := do
  if δ d.name == some d.value.body then
    let a ← inspect H.types H.values n d.value.body d.ty
    return ⟨a.ty.term :: H.types,Kernel.Model.push H.values (Kernel.const d.name)⟩
  else none

def load (n : Nat) (δ : String → Option Term) : Header → List Decl → Option Header
  | H, [] => some H
  | H, d::ds => (add H n δ d).bind (fun K => load n δ K ds)

theorem shift_bot {i f} (h : search n σ bot = some i) :
    search (n+1) (Kernel.Model.push σ (Kernel.const f)) bot = some (i+1) := by
  rw [search,List.range_succ_eq_map,List.find?_cons]
  have e : (Kernel.Model.push σ (Kernel.const f) 0 == bot) = false := rfl
  simp only [e,List.find?_map]
  exact congrArg (Option.map Nat.succ) h

def Total (r : Rules) (d : Decl) :=
  SN r d.ty ∧ SN r d.value.body ∧ SN r (Kernel.const d.name) ∧ d.ty ≠ bot

variable {H K : Header} {d : Decl} {ds : List Decl} {reg : Kernel.Registry} {δ : String → Option Term} {str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}

theorem add_sound (c : Certified (reg.rules δ str) H) (p : add H n δ d = some K)
    (closed : ∀ {f z}, δ f = some z → inScope 0 z) :
    Certified (reg.rules δ str) K ∧ Total (reg.rules δ str) d := by
  obtain ⟨P,⟨i,look,anchor⟩,rfl⟩ := c
  unfold add at p
  split at p
  · rename_i eq
    have de := eq_of_beq eq
    obtain ⟨a,e,h⟩ := Option.bind_eq_some_iff.mp p
    cases h
    have ok := reg.stable δ (@closed) str
    have accepted : check P.ctx P.values n d.value.body d.ty := Option.isSome_iff_exists.mpr ⟨_,e⟩
    obtain ⟨_,_,sn,sty⟩ := sound ok P accepted
    have step : Kernel.Steps (reg.rules δ str) (subst P.values a.expr.template) d.value.body := by
      exact a.expr.linked _
    let Q := P.defineVersion ok _ _ a.expr.version n a.typed (Kernel.const d.name)
      (by simp [Kernel.const,inScope]) (.inr ⟨d.name,d.value.body,rfl,de,step⟩)
    refine ⟨⟨Q,⟨i+1,shift_bot look,anchor⟩,rfl⟩,sty,sn,?_,?_⟩
    · exact (Kernel.Candidate.top _).delta de sn
    · intro e
      rw [e,bot,consistent (reg := reg) (@closed) P look anchor] at accepted
      contradiction
  · contradiction

theorem load_sound (c : Certified (reg.rules δ str) H) (p : load n δ H ds = some K)
    (closed : ∀ {f z}, δ f = some z → inScope 0 z) :
    Certified (reg.rules δ str) K ∧ ∀ d ∈ ds, Total (reg.rules δ str) d := by
  induction ds generalizing H with
  | nil => cases p; exact ⟨c,by simp⟩
  | cons d ds ih =>
    obtain ⟨L,e,h⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨step,m⟩ := add_sound c e (@closed)
    obtain ⟨final,a⟩ := ih step h
    exact ⟨final,List.forall_mem_cons.mpr ⟨m,a⟩⟩

def verify (H : Header) (n : Nat) (ds : List Decl) (t a : Term) :=
  prepare ds && (load n (Kernel.eager (library ds)) H ds).any fun K =>
    check K.types K.values n t a

def rules (reg : Kernel.Registry) (str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output)
    (ds : List Decl) := reg.rules (Kernel.eager (library ds)) str

theorem verified (c : Stable (rules reg str ds) → Certified (rules reg str ds) H)
    (p : verify H n ds t a) :
    (∀ d ∈ ds, Total (rules reg str ds) d) ∧ SN (rules reg str ds) t ∧
    SN (rules reg str ds) a ∧ a ≠ bot := by
  obtain ⟨lib,h⟩ := Bool.and_eq_true_iff.mp p
  have cl : ∀ {f z}, Kernel.eager (library ds) f = some z → inScope 0 z :=
    fun q => (safe_library lib).closed_body q
  have ok := reg.stable _ (@cl) str
  cases e : load n (Kernel.eager (library ds)) H ds with
  | none => simp [e] at h
  | some K =>
    obtain ⟨⟨P,⟨i,look,anchor⟩,rfl⟩,all⟩ := load_sound (reg := reg) (c ok) e (@cl)
    have aok : check P.ctx P.values n t a := by simpa [e,header] using h
    obtain ⟨_,_,x,y⟩ := sound ok P aok
    refine ⟨all,x,y,?_⟩
    intro q
    subst a
    rw [bot,consistent (reg := reg) (@cl) P look anchor] at aok
    contradiction

theorem terminated (c : Stable (rules reg str ds) → Certified (rules reg str ds) H)
    (p : verify H n ds t a) (ground : Term → Prop) :
    Acc (fun u v => Kernel.PolicyStep (rules reg str ds) (library ds) ground v u) t :=
  Kernel.policy_normalization (safe_library (Bool.and_eq_true_iff.mp p).1) ground
    (verified (reg := reg) (str := str) c p).2.1

end Tautic.Dependent.Link.Source
