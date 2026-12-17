import Tautic.KernelTerms

namespace Tautic.Kernel
open Term

-- Definition lookup contains only names eligible for transparent delta.
-- A primitive redex is restricted to the two primitive operation tags.
structure Rules where
  unfoldDef : String → Option Term
  parameters : String → Option Nat
  computeZ : ZOp → Terms → Option Term
  computeStr : StrOp → Terms → Option Term

def Constructor (t : Term) : Prop := ∃ f n xs, t = apps (ctor f n) xs

inductive Root (r : Rules) : Term → Term → Prop where
  | beta (a b x) : Root r (app (lam a b) x) (inst b x)
  | zeta (a x b) : Root r (letE a x b) (inst b x)
  | delta {f b} : r.unfoldDef f = some b → Root r (const f) b
  | iota {f ps params m name fields bs t} :
      r.parameters f = some params.length →
      bs.find? (fun b : Branch => b.1 == name) = some (name,List.length fields,t) →
      Root r (casesOn f ps m (apps (ctor f name) (params ++ fields)) bs)
        (subst (replace fields) t)
  | fixR {k a b xs x} : xs[k]? = some x → Constructor x →
      Root r (apps (fix k a b) xs) (apps (inst b (fix k a b)) xs)
  | groupR {ds i k a b xs x} : ds[i]? = some (k,a,b) → xs[k]? = some x → Constructor x →
      Root r (apps (group ds i) xs)
        (apps (subst (replace ((List.range ds.length).map (group ds))) b) xs)
  | intR {op xs v} : r.computeZ op xs = some v → Root r (intOp op xs) v
  -- NbE fires on identical neutral values. Close this rule under all
  -- substitutions, including those that send a variable to a neutral call.
  | strRefl (x) : Root r (strOp .eq [x,x]) (ctor "Bool" "True")
  | strR {op xs v} : r.computeStr op xs = some v → Root r (strOp op xs) v

-- Compatible closure: a step may reduce ANY child under any number of
-- binders, including a dead argument. There is no evaluation strategy.
inductive Step (r : Rules) : Term → Term → Prop where
  | root {t u} : Root r t u → Step r t u
  | under {t u} (h : Head) (l : Edges) (k : Nat) (rs : Edges) :
      Step r t u → Step r (node h (l ++ (k,t)::rs)) (node h (l ++ (k,u)::rs))

inductive Steps (r : Rules) : Term → Term → Prop where
  | refl {t} : Steps r t t
  | tail {t u v} : Steps r t u → Step r u v → Steps r t v

def Plus (r : Rules) (t v : Term) := ∃ u, Step r t u ∧ Steps r u v
abbrev SN (r : Rules) (t : Term) := Acc (fun u v => Step r v u) t

variable {r : Rules} {t u v : Term}

theorem Step.left (s : Step r t u) (x) : Step r (app t x) (app u x) :=
  .under .app [] 0 [plain x] s

theorem Step.right (f) (s : Step r t u) : Step r (app f t) (app f u) :=
  .under .app [plain f] 0 [] s

theorem stepsUnder (s : Steps r t u) (h : Head) (l : Edges) (k : Nat) (rs : Edges) :
    Steps r (node h (l ++ (k,t)::rs)) (node h (l ++ (k,u)::rs)) := by
  induction s with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (.under _ _ _ _ step)

theorem stepsLeft (s : Steps r t u) (x) : Steps r (app t x) (app u x) :=
  stepsUnder s .app [] 0 [plain x]

theorem stepsRight (f) (s : Steps r t u) : Steps r (app f t) (app f u) :=
  stepsUnder s .app [plain f] 0 []

theorem sn_steps (h : SN r t) (s : Steps r t u) : SN r u := by
  induction s with
  | refl => exact h
  | tail _ step ih => exact ih.inv step

theorem Steps.trans (p : Steps r t u) (q : Steps r u v) : Steps r t v := by
  induction q with
  | refl => exact p
  | tail _ s ih => exact .tail ih s

theorem Steps.first (p : Steps r t u) (q : Step r u v) : Plus r t v := by
  induction p generalizing v with
  | refl => exact ⟨_,q,.refl⟩
  | tail _ s ih =>
    obtain ⟨w,a,b⟩ := ih s
    exact ⟨w,a,.tail b q⟩

theorem no_cycle (h : SN r t) : ¬ Plus r t t := by
  induction h with
  | intro t _ ih =>
    rintro ⟨u,s,back⟩
    exact ih u s (back.first s)

theorem sn_child {h : Head} {l : Edges} {k : Nat} {rs : Edges}
    (ok : SN r (node h (l ++ (k,t)::rs))) : SN r t := by
  let wrap := fun x => node h (l ++ (k,x)::rs)
  suffices ∀ v, SN r v → ∀ x, v = wrap x → SN r x from this _ ok t rfl
  intro v a
  induction a with
  | intro v _ ih =>
    rintro x rfl
    exact .intro x fun y red => ih (wrap y) (.under h l k rs red) y rfl

end Tautic.Kernel
