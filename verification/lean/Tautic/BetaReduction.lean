import Tautic.CumulativeCheck

namespace Tautic.Dependent.Beta
open Tm
open Quasi (Full Formed Valid)
open Kernel.Embed (raw)

variable {Γ : Ctx} {a b c d f t u v x y : Tm} {i j : SortK}

inductive Step : Tm → Tm → Prop where
  | beta (a b x) : Step (.app (.lam a b) x) (inst b x)
  | fn {a c} (b) : Step a c → Step (.lam a b) (.lam c b)
  | fnBody {b d} (a) : Step b d → Step (.lam a b) (.lam a d)
  | prod {a c} (b) : Step a c → Step (.pi a b) (.pi c b)
  | prodBody {b d} (a) : Step b d → Step (.pi a b) (.pi a d)
  | left {f g} (x) : Step f g → Step (.app f x) (.app g x)
  | right {x y} (f) : Step x y → Step (.app f x) (.app f y)

theorem Step.conv (h : Step t u) : Conv t u := by
  induction h with
  | beta => exact .beta _ _ _
  | fn _ _ p => exact .lamC p (.refl _)
  | fnBody _ _ p => exact .lamC (.refl _) p
  | prod _ _ p => exact .piC p (.refl _)
  | prodBody _ _ p => exact .piC (.refl _) p
  | left _ _ p => exact .appC p (.refl _)
  | right _ _ p => exact .appC (.refl _) p

theorem Step.rename (h : Step t u) (ρ) : Step (ren ρ t) (ren ρ u) := by
  induction h generalizing ρ with
  | beta => rw [ren_inst]; exact .beta _ _ _
  | fn _ _ p => exact .fn _ (p _)
  | fnBody _ _ p => exact .fnBody _ (p _)
  | prod _ _ p => exact .prod _ (p _)
  | prodBody _ _ p => exact .prodBody _ (p _)
  | left _ _ p => exact .left _ (p _)
  | right _ _ p => exact .right _ (p _)

theorem Step.embed (h : Step t u) (r) : Kernel.Step r (raw t) (raw u) := by
  induction h with
  | beta => rw [Kernel.Embed.inst_raw]; exact .root (.beta _ _ _)
  | fn b _ p => exact .under .lam [] 0 [Kernel.bindOne (raw b)] p
  | fnBody a _ p => exact .under .lam [Kernel.plain (raw a)] 1 [] p
  | prod b _ p => exact .under .pi [] 0 [Kernel.bindOne (raw b)] p
  | prodBody a _ p => exact .under .pi [Kernel.plain (raw a)] 1 [] p
  | left _ _ p => exact p.left _
  | right _ _ p => exact p.right _

theorem change_ctx (p : Full (a :: Γ) t b) (h : Formed Γ a) (e : Conv a c) :
    Full (c :: Γ) t b := by
  obtain ⟨_,k⟩ := h
  have s : Quasi.Fits (a :: Γ) (c :: Γ) var := by
    intro i ty q
    rw [sub_id]
    cases q with
    | here => exact .conv (.var .here) (k.weaken c) (e.symm.rename _)
    | there m => exact .var (.there m)
  simpa only [sub_id] using p.substitute s

theorem inst_conv (b) (h : Conv x y) : Conv (inst b x) (inst b y) :=
  .trans (.symm (.beta (sort .prop) b _)) (.trans (.appC (.refl _) h) (.beta _ _ _))

def Preserved (Γ : Ctx) (t a : Tm) := ∀ {u}, Step t u → Full Γ u a

def Lambda (Γ : Ctx) (t a : Tm) :=
  ∀ {d f b c}, t = lam d f → Conv a (pi b c) → Formed Γ b → Formed (b :: Γ) c → Full (b :: Γ) f c

theorem cast_body (p : Full (a :: Γ) f b) (h : Formed Γ a)
    (e : Conv (pi a b) (pi c d)) (k : Formed (c :: Γ) d) : Full (c :: Γ) f d := by
  obtain ⟨l,m⟩ := Parallel.products e
  obtain ⟨_,q⟩ := k
  exact .conv (change_ctx p h l) q m

theorem preservation (p : Full Γ t a) : Preserved Γ t a ∧ Lambda Γ t a := by
  induction p with
  | sort | var =>
    constructor
    · intro u s; cases s
    · intro _ _ _ _ e; contradiction
  | pi h k i j =>
    constructor
    · intro u s
      cases s with
      | prod _ q => exact .pi (i.1 q) (change_ctx k ⟨_,h⟩ q.conv)
      | prodBody _ q => exact .pi h (j.1 q)
    · intro _ _ _ _ e; contradiction
  | lam h k l i _ z =>
    constructor
    · intro u s
      cases s with
      | fn _ q =>
        have e := q.conv
        have m := Full.lam (i.1 q) (change_ctx k ⟨_,h⟩ e) (change_ctx l ⟨_,h⟩ e)
        exact .conv m (.pi h k) (.piC e.symm (.refl _))
      | fnBody _ q => exact .lam h k (z.1 q)
    · intro _ _ _ _ e g _ w
      cases e
      exact cast_body l ⟨_,h⟩ g w
  | app h k l m _ _ i j =>
    constructor
    · intro u s
      cases s with
      | beta => exact (i.2 rfl (.refl _) ⟨_,h⟩ ⟨_,k⟩).applyArg m
      | left _ q => exact .app h k (i.1 q) m
      | right _ q =>
        exact .conv (.app h k l (j.1 q)) (k.applyArg m) (inst_conv _ q.conv.symm)
    · intro _ _ _ _ e; contradiction
  | @eta Γ a b t _ _ _ d h k l i _ _ j =>
    constructor
    · intro u s
      exact .eta (i.1 s) h k (j.1 (.left _ (s.rename _)))
    · intro _ _ _ _ e g _ w
      subst t
      have r := j.1 (Step.beta _ _ _)
      rw [Parallel.undo_push] at r
      exact cast_body r ⟨_,h⟩ g w
  | lift _ l i =>
    constructor
    · exact fun q => .lift (i.1 q) l
    · intro _ _ _ _ _ e; exact False.elim (Parallel.pi_not_sort e.symm)
  | conv _ k e i _ =>
    constructor
    · exact fun q => .conv (i.1 q) k e
    · intro _ _ _ _ r s; exact i.2 r (e.trans s)

inductive Rigid : Tm → Prop where
  | sort (i) : Rigid (.sort i)
  | pi (a b) : Rigid (.pi a b)

theorem Rigid.wk {t} (h : Rigid t) : Rigid (Dependent.wk t) := by
  cases h with
  | sort => exact .sort _
  | pi => exact .pi _ _

theorem safe (p : Full Γ t a) :
    (Rigid t → ∃ i, Conv a (sort i)) ∧ (∀ {f x}, t = app f x → Rigid f → False) := by
  induction p with
  | lift _ _ i => exact ⟨fun _ => ⟨_,.refl _⟩,i.2⟩
  | sort | pi =>
    constructor
    · exact fun _ => ⟨_,.refl _⟩
    · intro _ _ e; contradiction
  | var | lam =>
    constructor
    · intro h; cases h
    · intro _ _ e; contradiction
  | app _ _ _ _ _ _ i _ =>
    constructor
    · intro h; cases h
    · intro _ _ e s
      cases e
      obtain ⟨_,c⟩ := i.1 s
      exact Parallel.pi_not_sort c
  | eta _ _ _ _ i _ _ j =>
    exact ⟨fun h => False.elim (j.2 rfl h.wk),i.2⟩
  | conv _ _ e i _ =>
    refine ⟨?_,i.2⟩
    intro h
    obtain ⟨_,l⟩ := i.1 h
    exact ⟨_,e.symm.trans l⟩

end Tautic.Dependent.Beta
