import Tautic.KernelKindConversion

namespace Tautic.Kernel.CC
open Tautic.Dependent

structure Entry where
  t : Tm
  k : K
  a : Form k

abbrev Context := List Entry

abbrev bind (t : Tm) {k} (a : Form k) (Γ : Context) := Entry.mk t k a :: Γ

inductive Local : Context → Nat → Tm → {k : K} → Form k → Prop where
  | here {Γ t k} {a : Form k} : Local (bind t a Γ) 0 (wk t) (renF Nat.succ a)
  | there {Γ t i k d} {a : Form k} : Local Γ i t a →
      Local (d::Γ) (i+1) (wk t) (renF Nat.succ a)

abbrev prop := Tm.sort .prop
def level : K → SortK
  | .one => .prop
  | _ => .type 0

-- Type computation is recorded by purely syntactic forms and expressions.
-- A conversion requires the raw and the annotated conversion derivations.
mutual
  inductive Formed : Context → Tm → {k : K} → Form k → Prop where
    | prop {Γ} : Formed Γ CC.prop .prop
    | el {Γ p c} : Derives Γ p CC.prop .prop c → Formed Γ p (.el c)
    | prod {Γ a b k l} {A : Form k} {B : Form l} :
        l ≠ .one → Formed Γ a A → Formed (bind a A Γ) b B →
        Formed Γ (.pi a b) (.prod A B)

  inductive Derives : Context → Tm → Tm → {k : K} → Form k → Expr k → Prop where
    | var {Γ t i k} {A : Form k} : Local Γ i t A → Derives Γ (.var i) t A (.var k i)
    | all {Γ a b k} {A : Form k} {p} :
        Formed Γ a A → Derives (bind a A Γ) b prop .prop p →
        Derives Γ (.pi a b) prop .prop (.all A p)
    | intro {Γ a b t k} {A : Form k} {p z} : Formed Γ a A →
        Derives (bind a A Γ) t b (.el p) z →
        Derives Γ (.lam a t) (.pi a b) (.el (.all A p)) (.default .one)
    | elim {Γ a b f x k} {A : Form k} {p z u} :
        Derives Γ f (.pi a b) (.el (.all A p)) z → Derives Γ x a A u →
        Derives Γ (.app f x) (Dependent.inst b x) (.el (sub (single u) p)) (.default .one)
    | lam {Γ a b t k l} {A : Form k} {B : Form l} {v} :
        l ≠ .one → Formed Γ a A → Derives (bind a A Γ) t b B v →
        Derives Γ (.lam a t) (.pi a b) (.prod A B) (.lam k v)
    | app {Γ a b f x k l} {A : Form k} {B : Form l} {v u} :
        Derives Γ f (.pi a b) (.prod A B) v → Derives Γ x a A u →
        Derives Γ (.app f x) (Dependent.inst b x) (subF (single u) B) (.app v u)
    | conv {Γ t a b k i} {A B : Form k} {v} :
        Derives Γ t a A v → Typed (Γ.map Entry.t) b (.sort i) →
        Conv a b → EqF A B → Derives Γ t b B v
end

variable {Γ : Context} {t a b : Tm} {k : K} {A : Form k} {v : Expr k}

theorem Local.erase {i} (h : Local Γ i a A) : Has (Γ.map Entry.t) i a := by
  induction h with
  | here => exact .here
  | there _ ih => exact .there ih

theorem top_level {k} (h : k ≠ .one) : level k = .type 0 := by
  cases k <;> simp_all [level]

theorem to_prop (k) : piSort (level k) .prop = .prop := by cases k <;> rfl

theorem to_type (k) : piSort (level k) (.type 0) = .type 0 := by cases k <;> rfl

mutual
  theorem Formed.typed {Γ a k} {A : Form k} (h : Formed Γ a A) :
      Typed (Γ.map Entry.t) a (.sort (level k)) := by
    match h with
    | .prop => exact .universeK (a := .prop) rfl
    | .el h => exact h.typed
    | .prod l h j =>
      have p := Typed.piK h.typed j.typed
      rw [top_level l,to_type] at p
      exact p

  theorem Derives.typed {Γ a t k} {A : Form k} {v : Expr k} (h : Derives Γ t a A v) :
      Typed (Γ.map Entry.t) t a := by
    match h with
    | .var m => exact .variableK m.erase
    | .all h j =>
      have p := Typed.piK (j := .prop) h.typed j.typed
      rw [to_prop] at p
      exact p
    | .intro h j => exact .lamK h.typed j.typed
    | .elim h j => exact .appK h.typed j.typed
    | .lam _ h j => exact .lamK h.typed j.typed
    | .app h j => exact .appK h.typed j.typed
    | .conv h j e _ => exact .conversion h.typed j e
end

end Tautic.Kernel.CC
