import Tautic.BetaReduction

namespace Tautic.Dependent.Beta
open Tm
open Quasi (Full Formed Valid)
open Kernel.Embed (raw)

variable {Γ : Ctx} {a b c d f t u v x y : Tm} {i j : SortK}

def TypedTerm (t : Tm) := ∃ Γ a, Full Γ t a

inductive Part : Tm → Tm → Prop where
  | fnA (a b) : Part a (.lam a b)
  | fnB (a b) : Part b (.lam a b)
  | piA (a b) : Part a (.pi a b)
  | piB (a b) : Part b (.pi a b)
  | funT (a b) : Part a (.app a b)
  | argT (a b) : Part b (.app a b)

theorem part_typed (p : Full Γ t a) : ∀ {u}, Part u t → TypedTerm u := by
  induction p with
  | sort | var => intro u h; cases h
  | lam p _ q =>
    intro u h
    cases h with
    | fnA => exact ⟨_,_,p⟩
    | fnB => exact ⟨_,_,q⟩
  | pi p q =>
    intro u h
    cases h with
    | piA => exact ⟨_,_,p⟩
    | piB => exact ⟨_,_,q⟩
  | app _ _ p q =>
    intro u h
    cases h with
    | funT => exact ⟨_,_,p⟩
    | argT => exact ⟨_,_,q⟩
  | lift _ _ i | conv _ _ _ i _ | eta _ _ _ _ i _ _ _ => exact i

theorem TypedTerm.part (p : TypedTerm t) (h : Part u t) : TypedTerm u := by
  obtain ⟨_,_,q⟩ := p
  exact part_typed q h

theorem TypedTerm.safe_app (p : TypedTerm (.app f x)) : ¬ Rigid f := by
  obtain ⟨_,_,q⟩ := p
  exact (safe q).2 rfl

inductive Many : Tm → Tm → Prop where
  | refl {t} : Many t t
  | tail {t u v} : Many t u → Step u v → Many t v

theorem Many.trans (h : Many t u) (k : Many u v) : Many t v := by
  induction k with
  | refl => exact h
  | tail _ s i => exact .tail i s

theorem Many.left (h : Many t u) (x) : Many (.app t x) (.app u x) := by
  induction h with
  | refl => exact .refl
  | tail _ s i => exact .tail i (.left _ s)

theorem Many.right (h : Many t u) (x) : Many (.app x t) (.app x u) := by
  induction h with
  | refl => exact .refl
  | tail _ s i => exact .tail i (.right _ s)

theorem Many.fn (h : Many t u) (b) : Many (.lam t b) (.lam u b) := by
  induction h with
  | refl => exact .refl
  | tail _ s i => exact .tail i (.fn _ s)

theorem Many.prod (h : Many t u) (b) : Many (.pi t b) (.pi u b) := by
  induction h with
  | refl => exact .refl
  | tail _ s i => exact .tail i (.prod _ s)

theorem Many.keep (h : Many t u) (p : Full Γ t a) : Full Γ u a := by
  induction h with
  | refl => exact p
  | tail _ s i => exact (preservation i).1 s

theorem Many.typed (h : Many t u) (p : TypedTerm t) : TypedTerm u := by
  obtain ⟨_,_,q⟩ := p
  exact ⟨_,_,h.keep q⟩

def Less (u t) := Step t u ∨ Part u t

theorem accessible (r : Kernel.Rules) (p : Kernel.SN r (raw t)) : Acc Less t := by
  suffices ∀ x, Kernel.SN r x → ∀ u, x = raw u → Acc Less u from this _ p t rfl
  intro x h
  induction h with
  | intro x hv ih =>
    rintro u rfl
    have k : ∀ v, Step u v → Acc Less v := fun v l => ih _ (l.embed r) _ rfl
    clear ih hv
    induction u with
    | sort | var =>
      constructor
      rintro v (l|l)
      · exact k _ l
      · cases l
    | lam a b i j =>
      constructor
      rintro v (l|l)
      · exact k _ l
      · cases l with
        | fnA => exact i fun v s => (k _ (.fn b s)).inv (.inr (.fnA v b))
        | fnB => exact j fun v s => (k _ (.fnBody a s)).inv (.inr (.fnB a v))
    | pi a b i j =>
      constructor
      rintro v (l|l)
      · exact k _ l
      · cases l with
        | piA => exact i fun v s => (k _ (.prod b s)).inv (.inr (.piA v b))
        | piB => exact j fun v s => (k _ (.prodBody a s)).inv (.inr (.piB a v))
    | app a b i j =>
      constructor
      rintro v (l|l)
      · exact k _ l
      · cases l with
        | funT => exact i fun v s => (k _ (.left b s)).inv (.inr (.funT v b))
        | argT => exact j fun v s => (k _ (.right a s)).inv (.inr (.argT a v))

abbrev Smaller := Relation.TransGen Less

theorem Many.smaller (h : Many t u) (s : Smaller t v) : Smaller u v := by
  induction h with
  | refl => exact s
  | tail _ p i => exact .trans (.single (.inl p)) i

theorem Many.beta (h : Many t u) (s : Step u v) : Smaller v t := by
  induction h generalizing v with
  | refl => exact .single (.inl s)
  | tail _ p i => exact .trans (.single (.inl s)) (i p)

end Tautic.Dependent.Beta
