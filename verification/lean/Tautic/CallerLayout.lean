import Tautic.CallerContext
import Tautic.DataComparison

namespace Tautic.Control.Caller.Layout
open Recursive Tautic.Dependent.NbE

structure CtorEntry where
  name : String
  fields : List Expr
  fieldIsProp : List Bool

structure IndEntry where
  params : List String
  prop : Bool
  constructors : List CtorEntry

abbrev Env := String → Option IndEntry

def split : Expr → List Expr → Expr × List Expr
  | .app f x, args => split f (x :: args)
  | t, args => (t,args)

def known (db : Env) (t : Expr) :=
  match (split t []).1 with
  | .ind f => (db f).any IndEntry.prop
  | _ => false

def family : Expr → Option String
  | .app f _ => family f
  | .ind f => some f
  | _ => none

theorem head (db : Env) (t : Expr) : known db t = ((family t).bind db).any IndEntry.prop := by
  suffices ∀ es, (match (split t es).1 with
      | .ind f => (db f).any IndEntry.prop
      | _ => false) = ((family t).bind db).any IndEntry.prop from this []
  induction t using family.induct with
  | case1 f x ih => intro es; exact ih (x::es)
  | case2 => intro; rfl
  | case3 t h j => intro; cases t <;> first | rfl | solve_by_elim

def lookup (e : IndEntry) (c : String) := e.constructors.find? fun k => k.name == c

-- Actual signed subtraction, including the negative parameter positions.
def flag (db : Env) (f c : String) (pos : Nat) :=
  (db f).any fun e => (lookup e c).any fun k =>
    let j := (pos : Int) - e.params.length
    if 0 ≤ j ∧ j < k.fieldIsProp.length then k.fieldIsProp[j.toNat]?.getD false
    else if 0 ≤ j ∧ j < k.fields.length then k.fields[j.toNat]?.any (known db)
    else false

-- A complete mask for arbitrary metadata, including partially missing flags.
def flags (db : Env) (k : CtorEntry) :=
  k.fieldIsProp ++ (k.fields.drop k.fieldIsProp.length).map
    (fun t => ((family t).bind db).any IndEntry.prop)

def table (db : Env) : Data.Table := fun f c =>
  match db f with
  | none => ⟨0,[]⟩
  | some e => ⟨e.params.length, ((lookup e c).map (flags db)).getD []⟩

theorem flag_eq (db f c i) :
    flag db f c i = Data.skip (table db) (.ctor f c) i := by
  cases he : db f with
  | none => simp [flag, Data.skip, table, he]
  | some e =>
    cases hk : lookup e c with
    | none => simp [flag, Data.skip, table, he, hk]
    | some k =>
      simp only [flag, Data.skip, table, he, hk, Option.any_some, Option.map_some, Option.getD_some, flags]
      by_cases hi : i < e.params.length
      · rw [if_neg (by omega), if_neg (by omega)]
        simp [Nat.not_le.mpr hi]
      have nonneg : e.params.length ≤ i := by omega
      simp only [decide_eq_true nonneg, Bool.true_and, Int.toNat_sub]
      by_cases hj : i-e.params.length < k.fieldIsProp.length
      · rw [if_pos (by omega), List.getElem?_append_left hj]
      · rw [if_neg (by omega), List.getElem?_append_right (by omega),
            List.getElem?_map, List.getElem?_drop, Nat.add_sub_of_le (by omega)]
        split
        · cases k.fields[i-e.params.length]? <;> simp [head]
        · rw [List.getElem?_eq_none (by omega)]; rfl

theorem checked {db f c e k sorts} (entry : db f = some (e : IndEntry))
    (ctor : lookup e c = some k) (len : k.fields.length = (sorts : List Tautic.SortK).length)
    (valid : k.fieldIsProp = sorts.map fun s => decide (s = Tautic.SortK.prop)) (i) :
    flag db f c i = true ↔ ∃ j, i = e.params.length + j ∧ sorts[j]? = some .prop := by
  rw [flag_eq]
  have h : (table db f c).fields = sorts.map (fun s => decide (s = Tautic.SortK.prop)) := by
    simp only [table, entry, ctor, Option.map_some, Option.getD_some, flags, valid, List.length_map]
    rw [List.drop_eq_nil_of_le (by omega)]; simp
  rw [Data.checked_skip h]
  simp [table, entry]

-- Successful inferSort calls in the field telescope feed a Scala builder
-- in declaration order. No precomputed proof mask is assumed here.
def populate (k : CtorEntry) (sorts : List Tautic.SortK) :=
  { k with fieldIsProp := (sorts.foldl (fun (a : Array Bool) (s : Tautic.SortK) => a.push (decide (s = Tautic.SortK.prop))) (#[] : Array Bool)).toList }

theorem built {db f c e k sorts} (entry : db f = some (e : IndEntry))
    (ctor : lookup e c = some (populate k sorts))
    (len : k.fields.length = sorts.length) (i) :
    flag db f c i = true ↔ ∃ j, i = e.params.length + j ∧ sorts[j]? = some .prop := by
  apply checked entry ctor len
  have aux (ss : List Tautic.SortK) (a : Array Bool) :
      (ss.foldl (fun (a : Array Bool) (s : Tautic.SortK) => a.push (decide (s = Tautic.SortK.prop))) a).toList =
        a.toList ++ ss.map (fun s => decide (s = Tautic.SortK.prop)) := by
    induction ss generalizing a <;> simp [*]
  simpa only [populate, Array.toList_empty, List.nil_append] using aux sorts #[]

end Tautic.Control.Caller.Layout
