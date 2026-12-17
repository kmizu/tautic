import Tautic.KernelBranchTypes

namespace Tautic.Dependent.Link.Inductive.Branches
open Kernel Kernel.Term Source
variable {r : Rules} {M : Interpretation r} {ds : List Description} {C L : Context}
  {t a m x : Term} {xs ps : Terms} {n k : Nat} {us : List Family}

structure Goal where
  binders : Terms
  term : Term
  type : Term

def Goal.close (q : Goal) := q.binders.foldr lam q.term
def Goal.signature (q : Goal) := q.binders.foldr pi q.type

def passed (C : Context) (n : Nat) (q : Goal) :=
  Source.check C.types C.values n q.close q.signature

def Valid (r : Rules) (C : Context) (q : Goal) : Prop :=
  (∃ (p : Image C.values q.close) (a : Image C.values q.signature),
    Cumulative.HasType C.types p.term a.term) ∧
  SN r q.close ∧ SN r q.signature ∧ SN r q.term ∧ SN r q.type

theorem body_normal (h : SN r (xs.foldr lam t)) : SN r t := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    exact ih (sn_child (h := .lam) (l := [plain a]) (k := 1) (rs := []) h)

theorem passed_sound {q} (ok : Stable r) (h : ValidCtx r M C) (p : passed C n q) :
    Valid r C q := by
  obtain ⟨E,_,_⟩ := h
  obtain ⟨a,_⟩ := Option.isSome_iff_exists.mp p
  let P : Package r := ⟨C.types,C.values,fun _ => none,E,by intro i A e; contradiction⟩
  have ty := P.checked a.typed
  obtain ⟨_,k⟩ := ty.formed
  have u := sn_steps (Sem.Version.computes ok ty.term a.expr.version E.ready E.fit).normal
    (a.expr.linked r)
  have v := sn_steps (Sem.Version.computes ok k a.ty.version E.ready E.fit).normal
    (a.ty.linked r)
  exact ⟨⟨a.expr,a.ty,ty⟩,u,v,body_normal u,(telescope_normal v).2⟩

def dropPi : Nat → Term → Option Term
  | 0, t => some t
  | k+1, node .pi [(0,_),(1,b)] => dropPi k b
  | _, _ => none

-- Read the type of an open expression back into its original local context.
-- The result is a hint. It is checked in a separate, closed obligation.
def infer (C : Context) (n : Nat) (xs : Terms) (t : Term) : Option Term := do
  let p ← capture C.types C.values n (xs.foldr lam t)
  let q ← Cumulative.infer n C.types p.term
  let u ← NbE.normalize n q.val
  dropPi xs.length (subst C.values (Embed.raw u.val))

def target (k : Nat) (t : Term) : Option SortK := do
  match ← dropPi (k+1) t with
  | node (.sort i) [] => some i
  | _ => none

def indices (F : Family) (t : Term) : Option Terms := do
  let (f,as) := Reduce.spine t []
  if f == ind F.name && as.length == F.params.length + F.indices.length then
    return as.drop F.params.length
  else none

-- The identity function checks conversion or cumulativity in the
-- direction in which the result of elimination will be used.
def subsumes (xs : Terms) (a b : Term) : Goal :=
  ⟨xs,lam a (var 0),pi a (shift 1 b)⟩

def problem (F : Family) (xs ps : Terms) (m : Term) (c : CtorEntry) (b : Branch) :=
  Goal.mk (xs ++ instantiate ps c.fields) b.2.2 (branchBodyType F c ps m)

def matchGoals (C : Context) (n : Nat) (F : Family) (xs ps : Terms)
    (m s : Term) (bs : List Branch) (expected : Term) : Option (List Goal) := do
  let idx ← indices F (← infer C n xs s)
  let i ← target F.indices.length (← infer C n xs m)
  if ps.length == F.params.length && (F.level != .prop || i == .prop) &&
      bs.map (fun b => (b.1,b.2.1)) == F.constructors.map (fun c => (c.name,c.fields.length)) then
    let arms := (F.constructors.zip bs).map fun (c,b) => problem F xs ps m c b
    return ⟨xs,s,apps (ind F.name) (ps ++ idx)⟩ ::
      ⟨xs,m,motiveType F ps i⟩ :: subsumes xs (resultType m idx s) expected :: arms
  else none

end Tautic.Dependent.Link.Inductive.Branches
