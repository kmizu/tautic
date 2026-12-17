import Tautic.KernelProofTerms

namespace Tautic.Kernel.Linear
open Term Arithmetic

variable {x y z t : Term} {xs ys : Terms} {v : Term → Int}

variable {r : Rules} {σ : Sub} {Γ : Context} {a : Term} {n : Nat}

def Preserves (r : Rules) := ∀ {x y}, Step r x y → inScope 0 x → inScope 0 y

def CanClose (r : Rules) (t : Term) := ∃ u, Steps r t u ∧ inScope 0 u

theorem not_free (h : FreeHead t) : ¬ inScope 0 t := by
  induction h with
  | base => simp [inScope]
  | more _ _ k => exact fun c => k (scope_app.mp c).1
  | guard _ _ mem _ k => exact fun c => k (scope_args c _ mem)
  | blocked _ _ _ _ _ k => exact fun c => k (scope_cases.mp c).2.2.1

-- Open evidence for a false arithmetic proposition cannot have a closed
-- reduct. This matters for the bodies of functions taking hypotheses.
def evidence (cl : Preserves r) (v : Term → Int) (a : Term) : Candidate r where
  mem t := SN r t ∧ (CanClose r t → proves v a)
  sn p := p.1
  reduce p s := by
    refine ⟨p.1.inv s,?_⟩
    rintro ⟨u,q,h⟩
    exact p.2 ⟨_,(Steps.tail .refl s).trans q,h⟩
  expand n k := by
    refine ⟨.intro _ (fun _ s => (k s).1),?_⟩
    rintro ⟨u,q,h⟩
    cases q with
    | refl =>
      rcases n.live with f | ⟨y,s⟩
      · exact False.elim (not_free f h)
      · exact (k s).2 ⟨y,.refl,cl s h⟩
    | tail p s =>
      obtain ⟨_,first,rest⟩ := p.first s
      exact (k first).2 ⟨_,rest,h⟩

theorem closed_truth {cl : Preserves r} (m : (evidence cl v a).mem t) (c : inScope 0 t) :
    proves v a := m.2 ⟨_,.refl,c⟩

theorem no_absurd {cl : Preserves r} (m : (evidence cl v (ind "False")).mem t)
    (c : inScope 0 t) : False := by
  obtain ⟨q,e,h⟩ := closed_truth m c
  change some Claim.absurd = some q at e
  cases e
  exact h

theorem passive_steps {tag : Head} {es : Edges} (hp : Passive tag)
    (s : Steps r (node tag es) x) : ∃ ds, x = node tag ds ∧ Parallel r es ds := by
  induction s with
  | refl => exact ⟨_,rfl,.refl _⟩
  | tail _ q ih =>
    obtain ⟨_,rfl,h⟩ := ih
    rcases q.nodeInv with p | ⟨_,rfl,p⟩
    · exact False.elim (p.active hp)
    · exact ⟨_,rfl,h.step p⟩

theorem expose {es ds : Edges} (s : Parallel r es ds) (m : (0,x) ∈ es) :
    ∃ y, (0,y) ∈ ds ∧ Steps r x y := by
  induction s with
  | nil => cases m
  | cons h _ ih =>
    rcases List.mem_cons.mp m with e | q
    · cases e
      exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨y,hy,k⟩ := ih q
      exact ⟨_,List.mem_cons_of_mem _ hy,k⟩

theorem exposes {tag : Head} {es : Edges} (hp : Passive tag)
    (h : CanClose r (subst σ (node tag es))) (m : (0,x) ∈ es) :
    CanClose r (subst σ x) := by
  obtain ⟨y,s,q⟩ := h
  rw [sub_node] at s
  obtain ⟨ds,rfl,p⟩ := passive_steps hp s
  obtain ⟨z,hz,g⟩ := expose p (List.mem_map_of_mem (a := (0,x)) m)
  rw [lift_zero] at g
  rw [inScope] at q
  exact ⟨_,g,q _ hz⟩

def Supports (r : Rules) (σ : Sub) (v : Term → Int) (Γ : Context) :=
  ∀ i a, Γ i = some a → CanClose r (σ i) → proves v a

theorem from_closed (h : Supports r σ v Γ) (p : infer Γ n t = some a)
    (c : CanClose r (subst σ t)) : proves v a := by
  induction n generalizing t a with
  | zero => contradiction
  | succ n ih =>
    unfold infer at p
    split at p
    · contradiction
    · exact h _ _ p c
    · rename_i e
      cases Nat.succ.inj e
      exact verify_sound (fun x m _ q => ih q (exposes (by trivial) c (List.mem_cons_of_mem _ m))) p
    · contradiction

theorem realizes {e : Registry} {δ str} (ok : Stable (e.rules δ str))
    (cl : Preserves (e.rules δ str)) (hs : NormalSub (e.rules δ str) σ)
    (ctx : ∀ i a, Γ i = some a → (evidence cl v a).mem (σ i))
    (p : infer Γ n t = some a) (s : simple t) :
    (evidence cl v a).mem (subst σ t) :=
  ⟨simple_sn ok hs s,from_closed (fun i b q => (ctx i b q).2) p⟩

theorem any_uniform {e : Registry} {δ str} (ok : Stable (e.rules δ str))
    (cl : Preserves (e.rules δ str)) (p : infer (fun _ => none) n t = some a)
    (s : simple t) (v : Term → Int) : (evidence cl v a).mem t := by
  have q := realizes ok cl (σ := var) (v := v) var_sn (fun _ _ h => by contradiction) p s
  rwa [subst_id] at q

end Tautic.Kernel.Linear
