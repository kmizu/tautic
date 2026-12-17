import Tautic.KernelImport
import Tautic.KernelInlineSteps

namespace Tautic.Dependent.Link.Source
open Sem
open Kernel (Term Rules Stable SN inScope subst scopedAt scopedAt_iff)
variable {r : Rules} {Γ : Ctx} {σ : Kernel.Sub} {n : Nat} {t a : Term}

open Kernel.Inline

def entry (G : Table) (d : Decl) :=
  if d.value.transparent && !(d.value.groundOnly && d.value.arity > 0) then
    Kernel.idRedex (expand G d.ty) (expand G d.value.body)
  else Kernel.const d.name

def rewriteDecl (G : Table) (d : Decl) : Decl :=
  ⟨d.name,expand G d.ty,{d.value with body := expand G d.value.body}⟩


def update (G : Table) (d : Decl) : Table :=
  fun f => if d.name == f then entry G d else G f
def table (ds : List Decl) := ds.foldl update Kernel.const

def rewritten (ds : List Decl) := ds.map (rewriteDecl (table ds))

variable {H : Header} {ds : List Decl} {G : Table} {reg : Kernel.Registry}
    {str : Kernel.StrOp → List Kernel.Input → Option Kernel.Output}

def coherent (ds : List Decl) (G : Table) :=
  ds.all fun d =>
    scopedAt 0 (G d.name) && G d.name == entry G d &&
    (Kernel.eager (library ds) d.name == some d.value.body &&
    Kernel.eager (library (rewritten ds)) d.name == some (expand G d.value.body))

theorem fallback (ds : List Decl) (f) (absent : ∀ d ∈ ds, d.name ≠ f) (G : Table) :
    ds.foldl update G f = G f := by
  induction ds generalizing G with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forall_mem_cons] at absent
    rw [List.foldl_cons,ih absent.2]
    simp [update,absent.1]

theorem simulation (p : coherent ds (table ds)) :
    Simulation (table ds) (Kernel.eager (library ds)) (Kernel.eager (library (rewritten ds))) := by
  have on (d) (m : d ∈ ds) := List.all_eq_true.mp p d m
  constructor
  · intro f
    by_cases h : ∃ d ∈ ds, d.name = f
    · obtain ⟨d,m,rfl⟩ := h
      exact (scopedAt_iff _ _).mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (on d m)).1).1
    · have a : ∀ d ∈ ds, d.name ≠ f := fun d m e => h ⟨d,m,e⟩
      rw [table,fallback ds f a]
      simp [Kernel.const,inScope]
  · intro f b e
    obtain ⟨v,l,q⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨d,u,rfl⟩ := Option.map_eq_some_iff.mp l
    have he : d.name = f := eq_of_beq (List.find?_some (p := fun a : Decl => a.name == f) u)
    subst f
    have ok := Bool.and_eq_true_iff.mp (on d (List.mem_of_find?_eq_some u))
    have both := Bool.and_eq_true_iff.mp ok.2
    rw [eq_of_beq both.1] at e
    cases e
    have eq := eq_of_beq (Bool.and_eq_true_iff.mp ok.1).2
    unfold entry at eq
    split at eq
    · exact .inl ⟨_,eq⟩
    · exact .inr ⟨eq,eq_of_beq both.2⟩

-- Expand declarations in order. A second check against the final table
-- ensures that the expansions still simulate the global delta relation.
def unfolded (H : Header) (n : Nat) (ds : List Decl) (t a : Term) :=
  let G := table ds
  prepare ds && coherent ds G &&
    verify H n (rewritten ds) (expand G t) (expand G a)

theorem expanded (c : Stable (rules reg str (rewritten ds)) →
      Certified (rules reg str (rewritten ds)) H)
    (p : unfolded H n ds t a) :
    (∀ d ∈ ds, Total (rules reg str ds) d) ∧ SN (rules reg str ds) t ∧
    SN (rules reg str ds) a ∧ a ≠ bot := by
  simp only [unfolded,Bool.and_eq_true] at p
  obtain ⟨⟨_,coh⟩,final⟩ := p
  have sim := simulation coh
  obtain ⟨all,x,y,z⟩ := verified (reg := reg) (str := str) c final
  refine ⟨?_,reflect sim x,reflect sim y,?_⟩
  · intro d hd
    have m : rewriteDecl (table ds) d ∈ rewritten ds := List.mem_map_of_mem hd
    obtain ⟨ty,body,_,good⟩ := all _ m
    have both := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp coh d hd)).2
    have de := eq_of_beq (Bool.and_eq_true_iff.mp both).1
    have sn : SN (rules reg str ds) d.value.body := reflect sim body
    refine ⟨reflect sim ty,sn,(Kernel.Candidate.top _).delta de sn,?_⟩
    intro h
    apply good
    change expand (table ds) d.ty = bot
    rw [h]; rfl
  · intro h; apply z; rw [h]; rfl

end Tautic.Dependent.Link.Source
