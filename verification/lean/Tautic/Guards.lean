import Std
namespace Tautic.Guards

-- Shape after normalization, with each non-Pi application split at its head.
-- The two Boolean summaries record occurrences in the domain / arguments.
inductive FieldTy where
  | other (mentions : Bool)
  | selfApp (argMentions : Bool)
  | pi (domMentions : Bool) (cod : FieldTy)
  deriving Repr

def positive : FieldTy → Bool
  | .other b | .selfApp b => !b
  | .pi d c => !d && positive c

inductive Forbidden : FieldTy → Prop where
  | nested : Forbidden (.other true)
  | argument : Forbidden (.selfApp true)
  | negative (c) : Forbidden (.pi true c)
  | under (d) {c} : Forbidden c → Forbidden (.pi d c)

theorem positivity_exact (f) : positive f = true ↔ ¬ Forbidden f := by
  induction f with
  | other b =>
    cases b
    · exact ⟨(fun _ h => by cases h), fun _ => rfl⟩
    · exact ⟨(fun h => by contradiction), fun h => False.elim (h .nested)⟩
  | selfApp b =>
    cases b
    · exact ⟨(fun _ h => by cases h), fun _ => rfl⟩
    · exact ⟨(fun h => by contradiction), fun h => False.elim (h .argument)⟩
  | pi d c ih =>
    cases d
    · simp [positive, ih]
      exact ⟨fun hn h => by cases h with | under _ h => exact hn h,
             fun hn h => hn (.under false h)⟩
    · simp [positive, Forbidden.negative]

def checkInd (fields : List FieldTy) (indices : List Bool) :=
  fields.all positive && !indices.any id

theorem no_bad_occurrence {fs is} (h : checkInd fs is) :
    (∀ f ∈ fs, ¬ Forbidden f) ∧ true ∉ is := by
  simpa [checkInd, List.all_eq_true, positivity_exact] using h

-- A path contains one step per recursive constructor projection. The result
-- of a higher-order recursive field is a child at the supplied arguments.
inductive Path where
  | root
  | aliasOf (p : Path)
  | child (p : Path) (recursive : Bool)
  | unrelated

inductive Mark where
  | plain | equal | smaller
  deriving DecidableEq, Repr

def mark : Path → Mark
  | .root => .equal
  | .unrelated => .plain
  | .aliasOf p => mark p
  | .child p recursive => if recursive && mark p != .plain then .smaller else .plain

def steps : Path → Nat
  | .child p _ => steps p + 1
  | .aliasOf p => steps p
  | _ => 0

def follows : Path → Prop
  | .root => True
  | .unrelated => False
  | .aliasOf p => follows p
  | .child p b => follows p ∧ b = true

theorem tracked {p} (h : mark p ≠ .plain) : follows p := by
  induction p with
  | root => exact True.intro
  | unrelated => exact False.elim (h rfl)
  | aliasOf _ ih => exact ih h
  | child p b ih =>
    simp [mark] at h
    exact ⟨ih h.2, h.1⟩

theorem smaller {p} (h : mark p = .smaller) : follows p ∧ 0 < steps p := by
  refine ⟨tracked (by rw [h]; decide), ?_⟩
  induction p with
  | root | unrelated => contradiction
  | aliasOf _ ih => exact ih h
  | child => simp [steps]

def guarded (args : List Path) (recIndex : Nat) : Bool :=
  match args[recIndex]? with
  | some p => mark p == .smaller
  | none => false

theorem call_sound {args i} (h : guarded args i) :
    ∃ p, args[i]? = some p ∧ follows p ∧ steps p > 0 := by
  unfold guarded at h
  split at h
  · rename_i p hp
    exact ⟨p, hp, smaller (by simpa using h)⟩
  · contradiction

-- General accessibility (not a finite numeric height assumption). The
-- interpretation of each recursive projection must be a child of its parent.
variable {α : Type} {child : α → α → Prop}
inductive Projects (child : α → α → Prop) (root : α) : Path → α → Prop where
  | rootCase : Projects child root .root root
  | alias {p x} : Projects child root p x → Projects child root (.aliasOf p) x
  | next {p x y} : Projects child root p x → child y x → Projects child root (.child p true) y

theorem decreases {a b p} (proj : Projects child a p b) (h : mark p = .smaller) :
    Relation.TransGen child b a := by
  suffices (mark p = .equal ∧ b = a) ∨ Relation.TransGen child b a by
    exact this.resolve_left (by simp [h])
  clear h
  induction proj with
  | rootCase => exact .inl ⟨rfl, rfl⟩
  | alias _ ih => exact ih
  | next _ step ih =>
    right
    rcases ih with ⟨_,rfl⟩ | rest
    · exact .single step
    · exact Relation.TransGen.trans (.single step) rest

-- Calls may change the function identifier, including in a mutual block.
def call (child : α → α → Prop) (dest src : Nat × α) : Prop :=
  ∃ args i p, guarded args i ∧ args[i]? = some p ∧ Projects child src.2 p dest.2

theorem calls_wf (wf : WellFounded child) : WellFounded (call child) := by
  have ht : WellFounded (Relation.TransGen child) := wf.transGen
  apply Subrelation.wf _ (InvImage.wf (@Prod.snd Nat α) ht)
  rintro a b ⟨args, i, p, ok, hp, proj⟩
  exact decreases proj (by simpa [guarded, hp] using ok)

end Tautic.Guards

namespace Tautic.Audit

-- A dependency edge can originate in a type, a constructor, a body or a witness.
variable {Name : Type} (edge : Name → Name → Prop)
variable (isPartial isAxiom : Name → Prop) (uses : Name → Name → Prop)

inductive Reach (e : Name → Name → Prop) : Name → Name → Prop where
  | direct {a b} : e a b → Reach e a b
  | step {a b c} : Reach e a b → e b c → Reach e a c

theorem total_isolated (guard : ∀ a b, edge a b → ¬ isPartial a → ¬ isPartial b)
    {a b} (path : Reach edge a b) (total : ¬ isPartial a) : ¬ isPartial b := by
  induction path with
  | direct h => exact guard _ _ h total
  | step _ h ih => exact guard _ _ h ih

theorem transitive_audit
    (direct : ∀ a b, edge a b → isAxiom b → uses a b)
    (inheritUsed : ∀ a b c, edge a b → uses b c → uses a c)
    {a b} (path : Reach edge a b) (ha : isAxiom b) : uses a b := by
  have propagate : ∀ {x y}, Reach edge x y → ∀ c, uses y c → uses x c := by
    intro x y p
    induction p with
    | direct h => exact fun c => inheritUsed _ _ c h
    | step _ h ih => exact fun c u => ih c (inheritUsed _ _ _ h u)
  cases path with
  | direct e => exact direct _ _ e ha
  | step p e => exact propagate p b (direct _ _ e ha)

end Tautic.Audit
