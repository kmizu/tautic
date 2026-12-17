import Tautic.KernelRecursion
import Tautic.KernelModel
import Tautic.Environment

namespace Tautic.Kernel
open Term

variable {r : Rules} {f : String} {t u : Term}

theorem Candidate.delta (C : Candidate r) (p : r.unfoldDef f = some t) (h : C.mem t) :
    C.mem (const f) := by
  apply C.expand
  · exact ⟨(by intro a b he; cases he),.inl (by intro he; cases he),
      (by simp [const,dataHead]),.inr ⟨_,.root (.delta p)⟩⟩
  · intro y s
    rcases s.nodeInv with red | ⟨_,_,q⟩
    · rcases red.split with b | a
      · cases b
      · cases a with
        | delta look => rw [p] at look; cases look; exact h
    · cases q

theorem Model.Realizes.delta {Γ : Model.Ctx r} {A : Model.Ty Γ} {v : Model.Elem A}
    (ok : Stable r) (p : r.unfoldDef f = some t) (h : Model.Realizes t A v) :
    Model.Realizes (const f) A v := by
  intro ρ σ w
  have b := h ρ σ w
  rw [sub_closed (ok.closed p)] at b
  exact (A.rel _ _).delta p b

-- The larger relation can unfold every total definition, including opaque
-- proofs, without forcing an implementation to evaluate these definitions.
structure Definition where
  body : Term
  transparent : Bool
  isPartial : Bool
  groundOnly : Bool
  arity : Nat

abbrev Definitions := String → Option Definition

def eager (D : Definitions) (name : String) : Option Term :=
  (D name).bind fun d => if d.isPartial then none else some d.body

def visible (D : Definitions) (name : String) : Option Term :=
  (D name).bind fun d =>
    if d.transparent && !(d.groundOnly && d.arity > 0) then some d.body else none

structure Library (D : Definitions) : Prop where
  hidden : ∀ {name d}, D name = some d → d.isPartial = true → d.transparent = false
  closed : ∀ {name d}, D name = some d → d.isPartial = false → inScope 0 d.body

variable {D : Definitions}

theorem Library.closed_body (ok : Library D) (h : eager D f = some t) : inScope 0 t := by
  obtain ⟨d,look,p⟩ := Option.bind_eq_some_iff.mp h
  cases hp : d.isPartial <;> simp [hp] at p
  subst t
  exact ok.closed look hp

theorem Library.expand (ok : Library D) (lookup : D f = some d) (h : d.transparent = true) :
    eager D f = some d.body := by
  have p : d.isPartial = false := by
    cases hp : d.isPartial
    · rfl
    · rw [ok.hidden lookup hp] at h; contradiction
  simp [eager,lookup,p]

theorem Library.simulate (ok : Library D) (h : visible D f = some t) : eager D f = some t := by
  obtain ⟨d,lookup,p⟩ := Option.bind_eq_some_iff.mp h
  split at p
  · rename_i yes
    cases p
    exact ok.expand lookup (Bool.and_eq_true_iff.mp yes).1
  · contradiction

theorem Step.apps (h : Step r t u) (xs : Terms) : Step r (Kernel.apps t xs) (Kernel.apps u xs) := by
  induction xs generalizing t u with
  | nil => exact h
  | cons x xs ih => exact ih (h.left x)

theorem delta_refinement {δ ε : String → Option Term}
    (le : ∀ {n b}, δ n = some b → ε n = some b)
    (s : Step {r with unfoldDef := δ} t u) :
    Step {r with unfoldDef := ε} t u := by
  induction s with
  | under _ _ _ _ _ ih => exact .under _ _ _ _ ih
  | root a =>
    apply Step.root
    cases a with
    | delta h => exact .delta (le h)
    | beta => exact .beta _ _ _
    | zeta => exact .zeta _ _ _
    | iota h e => exact .iota h e
    | fixR h e => exact .fixR h e
    | groupR h e p => exact .groupR h e p
    | intR h => exact .intR h
    | strR h => exact .strR h
    | strRefl => exact .strRefl _

-- Parametric in the ground-value test. If the guard permits a ground spine
-- to unfold it costs one compatible delta step in the larger relation.
inductive PolicyStep (r : Rules) (D : Definitions) (ground : Term → Prop) : Term → Term → Prop where
  | basic {t u} : Step {r with unfoldDef := visible D} t u → PolicyStep r D ground t u
  | spine {f d xs} : D f = some d → d.transparent → d.groundOnly → 0 < d.arity →
      List.length xs = d.arity → (∀ x ∈ xs, ground x) →
      PolicyStep r D ground (apps (const f) xs) (apps d.body xs)
  | under {t u} (tag l k rs) : PolicyStep r D ground t u →
      PolicyStep r D ground (node tag (l ++ (k,t)::rs)) (node tag (l ++ (k,u)::rs))

theorem PolicyStep.simulate (ok : Library D) {ground} (s : PolicyStep r D ground t u) :
    Step {r with unfoldDef := eager D} t u := by
  induction s with
  | basic h => exact delta_refinement (fun p => ok.simulate p) h
  | spine h p _ _ _ _ => exact Step.apps (.root (.delta (ok.expand h p))) _
  | under _ _ _ _ _ ih => exact .under _ _ _ _ ih

theorem policy_normalization (ok : Library D) (ground)
    (h : SN {r with unfoldDef := eager D} t) :
    Acc (fun u v => PolicyStep r D ground v u) t := by
  induction h with
  | intro t _ ih =>
    exact .intro t fun u p => ih u (PolicyStep.simulate ok p)

open Tautic.Audit

-- The body obligation is local: the only global induction hypotheses
-- available to it are realizer judgments for direct total dependencies.
theorem definitions_realize {g : Graph} (order : checkOrder g)
    (name : Entry → String) (body : Entry → Term) (C : Entry → Candidate r)
    (lookup : ∀ a, totalDef g a → r.unfoldDef (name a) = some (body a))
    (localCheck : ∀ a, totalDef g a →
      (∀ b, totalDef g b → Audit.step g a b → (C b).mem (const (name b))) →
      (C a).mem (body a)) (a : Entry) (h : totalDef g a) :
    (C a).mem (body a) ∧ (C a).mem (const (name a)) := by
  induction a using (definitions_wf order).induction with
  | h a ih =>
    have p := localCheck a h fun b d e => (ih b ⟨h,d,e⟩ d).2
    exact ⟨p,(C a).delta (lookup a h) p⟩

theorem graph_library {g : Graph} (audit : checkGraph g)
    (metadata : ∀ {n d}, D n = some d →
      ∃ a ∈ g.toList, a.isPartial = d.isPartial ∧ a.transparent = d.transparent)
    (scope : ∀ {n d}, D n = some d → d.isPartial = false → inScope 0 d.body) :
    Library D := by
  refine ⟨?_,scope⟩
  intro n d look part
  obtain ⟨a,mem,p,q⟩ := metadata look
  exact q.symm.trans (partial_opaque audit mem (p.trans part)).1

end Tautic.Kernel
