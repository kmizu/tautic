import Tautic.CallerExecution

namespace Tautic.Control.Caller
open Recursive

/- Source dispatch is defined on the quotient that forgets binder spellings.
   Give one representative to each erased entry. The factorization theorems
   below prove independence of that choice for ALL raw Scala inputs. -/
def branches (bs : Branches) : List MatchBranch :=
  bs.map fun (f,n,b) => ⟨f,List.replicate n "",b⟩

def members (ds : Defs) : List (Definition × Value) :=
  ds.map fun (j,a,b) => (⟨"",j,b,b⟩,a)

def definitions (ds : List (Nat × Expr × Expr)) : List Definition :=
  ds.map fun (j,a,b) => ⟨"",j,a,b⟩

def metadata (n : Nat) : Registry := fun _ => some (List.replicate n "")

theorem fields (bs) : (branches bs).map eraseBranch = bs := by
  induction bs <;> simp [branches, eraseBranch] at * <;> assumption

theorem block (ds) : (members ds).map eraseDef = ds := by
  induction ds <;> simp [members, eraseDef] at * <;> assumption

theorem types (ds) : (definitions ds).map eraseDefinition = ds := by
  induction ds <;> simp [definitions, eraseDefinition] at * <;> assumption

theorem count {α : Type} (n f) (ps : List α) : parameters (metadata n) f ps = n := by
  simp [parameters, metadata]

def evalCaller (next : Engine) (c : List Value) (t : Expr) : Step Value :=
  match t with
  | .binder p a b => Creation.source next c (.binder p a b)
  | .matchE f n ps m v bs => Creation.source next c (.matchE (metadata n) f ps m v (branches bs))
  | .block true i ds => Creation.source next c (.mutual (definitions ds) i)
  | .block false 0 [(j,a,b)] => Creation.source next c (.fix j a b)
  | _ => evalStep next c t

def applyCaller (next : Engine) (v x : Value) : Step Value :=
  match v with
  | .binder false a b c => Site.source next (.lam a b c x)
  | .block true i ds c es => Site.source next (.mutual (members ds) i c es x)
  | .block false 0 [(j,a,b)] c es => Site.source next (.fix j a b c es x)
  | _ => applyStep (Scala.target next) v x

def caseCaller (next : Engine) (v : Value) (p : Data) : Step Value :=
  match v with
  | .ctor f name xs => Site.source next (.cases (metadata p.numParams) p.family p.params p.motive
      (branches p.branches) p.captured f name xs)
  | _ => caseStep (Scala.target next) v p

def layer (next : Engine) : Engine :=
  ⟨fun c t => (evalCaller next c t).run,
   fun f x => (applyCaller next f x).run,
   fun v p => (caseCaller next v p).run⟩

theorem layer_eq (next : Engine) : layer next = dispatch next (model next) := by
  unfold layer
  change _ = Calls.mk (fun c t => (evalStep next c t).run)
    (fun f x => (applyStep (model next) f x).run) (fun v p => (caseStep (model next) v p).run)
  congr 1
  · funext c t
    unfold evalCaller
    split <;> simp only [Creation.correct, Creation.erase, types, fields, count]
  · funext v x
    unfold applyCaller
    split <;> simp only [Site.correct, Site.observe, block, Scala.target_eq, handler_correct] <;> rfl
  · funext v p
    unfold caseCaller
    split <;> simp only [Site.correct, Site.observe, payload, fields, count, Scala.target_eq, handler_correct] <;> rfl

theorem arbitrary_site (next : Engine) (s : Site) :
    s.observe (layer next) = (s.source next).run := by
  rw [layer_eq, Site.correct]

theorem arbitrary_creation (next : Engine) (c : List Value) (t : Creation) :
    (layer next).eval c t.erase = (t.source next c).run := by
  rw [layer_eq, Creation.correct]; rfl

def engine : Nat → Engine
  | 0 => ⟨fun _ _ _ => none,fun _ _ _ => none,fun _ _ _ => none⟩
  | d+1 => layer (engine d)

theorem recursive_callers (d : Nat) : engine d = reference d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [engine, layer_eq, ih]; rfl

theorem full_runtime (fuel : Nat) :
    engine (fuel+1) = reference (fuel+1) ∧ SafeCalls (fuel+1) (engine (fuel+1)) := by
  rw [recursive_callers, ← (complete_runtime fuel).1]
  exact ⟨rfl,(complete_runtime fuel).2⟩

theorem all_sites (s : Site) (fuel : Nat) :
    ∃ r left, left ≤ fuel ∧
      (s.source (engine fuel)).run fuel = some (r,left) ∧
      s.observe (reference (fuel+1)) fuel = some (r,left) := by
  rw [← arbitrary_site, ← show engine (fuel+1) = layer (engine fuel) from rfl,
      ← (full_runtime fuel).1]
  have safe := (full_runtime fuel).2
  have h : Safe (fuel+1) (invoke (s.observe (engine (fuel+1)))) := by
    cases s <;> first | exact safe.apply _ _ | exact safe.cases _ _
  obtain ⟨r,u,e,le⟩ := h fuel (by omega)
  exact ⟨r,u,le,e,e⟩

theorem all_creations (t : Creation) (c : List Value) (fuel : Nat) :
    ∃ r left, left ≤ fuel ∧
      (t.source (engine fuel) c).run fuel = some (r,left) ∧
      (reference (fuel+1)).eval c t.erase fuel = some (r,left) := by
  rw [← arbitrary_creation, ← show engine (fuel+1) = layer (engine fuel) from rfl,
      ← (full_runtime fuel).1]
  obtain ⟨r,u,e,le⟩ := (full_runtime fuel).2.eval c t.erase fuel (by omega)
  exact ⟨r,u,le,e,e⟩

end Tautic.Control.Caller
