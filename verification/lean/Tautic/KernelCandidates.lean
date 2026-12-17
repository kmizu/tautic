import Tautic.KernelStrong

namespace Tautic.Kernel
open Term

-- Only terms blocked on a free variable may be stuck neutrals. In particular,
-- a closed stuck application is not automatically in every interpretation.
inductive FreeHead : Term → Prop where
  | base (i) : FreeHead (var i)
  | more {f} (x) : FreeHead f → FreeHead (app f x)
  | blocked {s} (f ps m bs) : FreeHead s → FreeHead (casesOn f ps m s bs)

  | guard {x} (head xs) : x ∈ xs → FreeHead x → FreeHead (apps head xs)

theorem scope_args {t : Term} {xs : Terms} (h : inScope 0 (apps t xs)) :
    ∀ x ∈ xs, inScope 0 x := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih =>
    change inScope 0 (apps (app t x) xs) at h
    have head (f : Term) (ys : Terms) (a : inScope 0 (apps f ys)) : inScope 0 f := by
      induction ys generalizing f with
      | nil => exact a
      | cons y ys step =>
        have p := step (app f y) a
        rw [app,inScope] at p
        exact p (plain f) (by simp)
    have p := head (app t x) xs h
    rw [app,inScope] at p
    exact List.forall_mem_cons.mpr ⟨p (plain x) (by simp),ih h⟩

def dataHead : Term → Prop
  | .node (.ctor _ _) [] => True
  | .node .app [(0,f),(0,_)] => dataHead f
  | _ => False

theorem Constructor.data {t : Term} (h : Constructor t) : dataHead t := by
  obtain ⟨f,n,xs,rfl⟩ := h
  suffices ∀ u, dataHead u → dataHead (apps u xs) from this _ (by simp [ctor,dataHead])
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro u hu
    exact ih (app u x) (by simpa [app,plain,dataHead])

structure Neutral (r : Rules) (t : Term) : Prop where
  noLam : ∀ a b, t ≠ lam a b
  ready : (¬ RecursiveHead t) ∨
    ∀ ys x v, Root r (app (apps t ys) x) v →
      ∃ g, Step r (apps t ys) g ∧ v = app g x
  noData : ¬ dataHead t
  live : FreeHead t ∨ ∃ v, Step r t v

structure Candidate (r : Rules) where
  mem : Term → Prop
  sn : ∀ {t}, mem t → SN r t
  reduce : ∀ {t u}, mem t → Step r t u → mem u
  expand : ∀ {t}, Neutral r t → (∀ {u}, Step r t u → mem u) → mem t

variable {r : Rules} {t u : Term}

theorem Neutral.more (n : Neutral r t) (x) : Neutral r (app t x) := by
  constructor
  · intro a b h; cases h
  · rcases n.ready with a | a
    · left; intro h; cases h; exact a (by assumption)
    · right; exact fun ys => a (x::ys)
  · simpa [app,plain,dataHead] using n.noData
  · rcases n.live with f | ⟨y,s⟩
    · exact .inl (.more x f)
    · exact .inr ⟨_,s.left x⟩

theorem Neutral.beta (r : Rules) (a b x) : Neutral r (app (lam a b) x) := by
  constructor
  · intro d e h; cases h
  · left; intro h; cases h with | more p => cases p
  · simp [app,plain,dataHead,lam]
  · exact .inr ⟨_,.root (.beta _ _ _)⟩

theorem Neutral.zeta (r : Rules) (a x b) : Neutral r (letE a x b) := by
  constructor
  · intro d e h; cases h
  · left; intro h; cases h
  · simp [letE,dataHead]
  · exact .inr ⟨_,.root (.zeta _ _ _)⟩

theorem no_var_step (i) : ¬ Step r (var i) u := by
  intro h
  cases h with
  | root a => rcases a.split with p | p <;> cases p

namespace Candidate

def top (r : Rules) : Candidate r where
  mem := SN r
  sn h := h
  reduce h s := h.inv s
  expand _ k := .intro _ (fun _ h => k h)

theorem steps (C : Candidate r) (a : C.mem t) (s : Steps r t u) : C.mem u := by
  induction s with
  | refl => exact a
  | tail _ h ih => exact C.reduce ih h

theorem variable_mem (C : Candidate r) (i) : C.mem (var i) := by
  apply C.expand
  · exact ⟨(fun _ _ h => by cases h), (.inl (fun h => by cases h)), (by simp [dataHead]), .inl (.base i)⟩
  · intro _ h; exact False.elim (no_var_step _ h)

def bottom (r : Rules) : Candidate r where
  mem t := SN r t ∧ ∀ {u}, Steps r t u → (∀ {v}, ¬ Step r u v) → FreeHead u
  sn a := a.1
  reduce a s := ⟨a.1.inv s,fun more => a.2 ((Steps.tail .refl s).trans more)⟩
  expand n k := by
    refine ⟨.intro _ fun _ h => (k h).1,?_⟩
    intro u s nf
    cases s with
    | refl =>
      rcases n.live with h | ⟨_,h⟩
      · exact h
      · exact False.elim (nf h)
    | tail p s =>
      obtain ⟨w,first,rest⟩ := p.first s
      exact (k first).2 rest nf

-- The bottom interpretation may be used with any relation that preserves
-- closedness. No global normalization or progress hypothesis is required.
theorem empty_closed (closed : ∀ {t u}, Step r t u → inScope 0 t → inScope 0 u)
    (ht : inScope 0 t) (a : (bottom r).mem t) : False := by
  have h := (bottom r).sn a
  induction h with
  | intro t _ ih =>
    by_cases red : ∃ u, Step r t u
    · obtain ⟨u,s⟩ := red
      exact ih u s (closed s ht) ((bottom r).reduce a s)
    · have free : FreeHead t := a.2 .refl (fun s => red ⟨_,s⟩)
      suffices ∀ v, FreeHead v → ¬ inScope 0 v from this _ free ht
      intro v hv
      induction hv with
      | base => simp [inScope]
      | @more f x _ k =>
        rw [app,inScope]
        exact fun ok => k (ok (plain f) (by simp))
      | guard _ _ mem _ k => exact fun ok => k (scope_args ok _ mem)
      | @blocked s f ps m bs _ k =>
        rw [Kernel.casesOn,inScope]
        exact fun ok => k (ok (plain s) (by simp))

theorem beta (C : Candidate r) (ok : Stable r) {a b x}
    (ann : SN r a) (arg : SN r x) (val : C.mem (inst b x)) :
    C.mem (app (lam a b) x) := by
  have body : SN r b := sn_of_sub ok (replace [x]) (C.sn val)
  induction ann generalizing b x with
  | intro a _ ai =>
    induction body generalizing x with
    | intro b _ bi =>
      induction arg with
      | intro x xs xi =>
        apply C.expand (.beta r a b x)
        intro y s
        rcases s.appInv with recH | ⟨_,_,eq,rfl⟩ | ⟨g,sg,rfl⟩ | ⟨z,sz,rfl⟩
        · cases recH.1
        · cases eq; exact val
        · rcases sg.lamInv with ⟨c,h,rfl⟩ | ⟨d,h,rfl⟩
          · exact ai c h (.intro _ xs) val (sn_of_sub ok _ (C.sn val))
          · exact bi d h (.intro _ xs) (C.reduce val (h.sub ok _))
        · exact xi z sz (C.steps val (steps_inst ok b (.tail .refl sz)))

theorem zeta (C : Candidate r) (ok : Stable r) {a b x}
    (ann : SN r a) (arg : SN r x) (val : C.mem (inst b x)) :
    C.mem (letE a x b) := by
  have body : SN r b := sn_of_sub ok (replace [x]) (C.sn val)
  induction ann generalizing b x with
  | intro a _ ai =>
    induction body generalizing x with
    | intro b _ bi =>
      induction arg with
      | intro x xs xi =>
        apply C.expand (.zeta r a x b)
        intro y s
        rcases s.letInv with rfl | ⟨c,h,rfl⟩ | ⟨z,sz,rfl⟩ | ⟨d,h,rfl⟩
        · exact val
        · exact ai c h (.intro _ xs) val (sn_of_sub ok _ (C.sn val))
        · exact xi z sz (C.steps val (steps_inst ok b (.tail .refl sz)))
        · exact bi d h (.intro _ xs) (C.reduce val (h.sub ok _))

-- A dependent function space. The result candidate may depend on the
-- argument and on its membership. Stability is only required on the domain.
def product (A : Candidate r) (B : ∀ x, A.mem x → Candidate r)
    (stable : ∀ {x y} (h : A.mem x) (s : Step r x y), B x h = B y (A.reduce h s)) :
    Candidate r where
  mem f := ∀ x (h : A.mem x), (B x h).mem (app f x)
  sn p := sn_child (h := .app) (l := []) (k := 0) (rs := [plain (var 0)])
    ((B _ (A.variable_mem 0)).sn (p _ (A.variable_mem 0)))
  reduce p s := fun x h => (B x h).reduce (p x h) (s.left x)
  expand := by
    intro t n k x hx
    have acc := A.sn hx
    induction acc with
    | intro x _ ih =>
      apply (B x hx).expand (n.more x)
      intro y red
      rcases red.appInv with recH | ⟨a,b,eq,_⟩ | ⟨f,s,rfl⟩ | ⟨z,s,rfl⟩
      · rcases n.ready with a | a
        · exact False.elim (a recH.1)
        · obtain ⟨f,s,rfl⟩ := a [] x _ recH.2
          exact k s x hx
      · exact False.elim (n.noLam a b eq)
      · exact k s x hx
      · rw [stable hx s]
        exact ih z s (A.reduce hx s)

theorem abstraction (ok : Stable r) (A : Candidate r)
    (B : ∀ x, A.mem x → Candidate r) (stable) {a b}
    (ann : SN r a) (body : ∀ x (h : A.mem x), (B x h).mem (inst b x)) :
    (A.product B stable).mem (lam a b) :=
  fun x h => (B x h).beta ok ann (A.sn h) (body x h)

def inter {ι : Sort u} (f : ι → Candidate r) : Candidate r where
  mem t := SN r t ∧ ∀ i, (f i).mem t
  sn h := h.1
  reduce h s := ⟨h.1.inv s,fun i => (f i).reduce (h.2 i) s⟩
  expand n k := ⟨.intro _ fun _ s => (k s).1,fun i =>
    (f i).expand n fun s => (k s).2 i⟩

end Candidate
end Tautic.Kernel
