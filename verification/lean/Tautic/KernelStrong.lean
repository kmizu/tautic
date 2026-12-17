import Tautic.KernelPrimitives

namespace Tautic.Kernel
open Term

inductive EdgeRed (r : Rules) : Edges → Edges → Prop where
  | head {t u k es} : Step r t u → EdgeRed r ((k,t)::es) ((k,u)::es)
  | tail {e es ds} : EdgeRed r es ds → EdgeRed r (e::es) (e::ds)

inductive Parallel (r : Rules) : Edges → Edges → Prop where
  | nil : Parallel r [] []
  | cons {t u k es ds} : Steps r t u → Parallel r es ds →
      Parallel r ((k,t)::es) ((k,u)::ds)

variable {r : Rules} {t u v : Term} {cs ds : Edges}

theorem Parallel.refl (cs : Edges) : Parallel r cs cs := by
  induction cs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .refl ih

theorem Parallel.step (a : Parallel r cs ds) {es} (b : EdgeRed r ds es) : Parallel r cs es := by
  induction a generalizing es with
  | nil => cases b
  | cons p q ih =>
    cases b with
    | head s => exact .cons (.tail p s) q
    | tail s => exact .cons p (ih s)

theorem EdgeRed.atPos (l : Edges) (k : Nat) (rs : Edges) (s : Step r t u) :
    EdgeRed r (l ++ (k,t)::rs) (l ++ (k,u)::rs) := by
  induction l with
  | nil => exact .head s
  | cons _ _ ih => exact .tail ih

theorem Step.nodeInv {h : Head} (s : Step r (node h cs) v) :
    Root r (node h cs) v ∨ ∃ ds, v = node h ds ∧ EdgeRed r cs ds := by
  generalize p : node h cs = n at s
  cases s with
  | root a => exact .inl (p.symm ▸ a)
  | under h l k rs a =>
    cases p
    exact .inr ⟨_,rfl,.atPos l k rs a⟩

abbrev EdgesSN (r : Rules) (es : Edges) := Acc (fun ys xs => EdgeRed r xs ys) es

theorem edges_cons (k) (a : SN r t) (b : EdgesSN r cs) : EdgesSN r ((k,t)::cs) := by
  induction a generalizing cs with
  | intro t _ left =>
    induction b with
    | intro cs sub right =>
      constructor
      intro ys h
      cases h with
      | head red => exact left _ red (.intro _ sub)
      | tail red => exact right _ red

theorem edges_sn (a : ∀ e ∈ cs, SN r e.2) : EdgesSN r cs := by
  induction cs with
  | nil => exact .intro _ fun _ h => by cases h
  | cons e es ih => exact edges_cons _ (a e (by simp)) (ih fun d hd => a d (by simp [hd]))

-- A head can fire after an arbitrary interleaving of reductions in the children.
theorem sn_node (h : Head) (es : Edges) (a : ∀ e ∈ es, SN r e.2)
    (b : ∀ {ds v}, Parallel r es ds → Root r (node h ds) v → SN r v) :
    SN r (node h es) := by
  suffices ∀ ds, EdgesSN r ds → Parallel r es ds → SN r (node h ds) from
    this es (edges_sn a) (.refl _)
  intro ds acc
  induction acc with
  | intro ds _ ih =>
    intro p
    constructor
    intro v s
    rcases Step.nodeInv s with root | ⟨ys,rfl,red⟩
    · exact b p root
    · exact ih ys red (p.step red)

inductive RecursiveHead : Term → Prop where
  | fix {k a b} : RecursiveHead (fix k a b)
  | group {ds i} : RecursiveHead (group ds i)
  | more {f x} : RecursiveHead f → RecursiveHead (app f x)

theorem RecursiveHead.apps_of {t : Term} (a : RecursiveHead t) (xs) :
    RecursiveHead (apps t xs) := by
  induction xs generalizing t with
  | nil => exact a
  | cons x xs ih => exact ih (.more a)

def Passive : Head → Prop
  | .sort _ | .ind _ | .ctor _ _ | .pi | .lam | .intTy | .intLit _
  | .strTy | .strLit _ | .farkas _ _ => True
  | _ => False

theorem RecursiveHead.active {h : Head} (a : RecursiveHead (node h cs)) : ¬ Passive h := by
  cases a <;> exact id

theorem Root.active {h : Head} (s : Root r (node h cs) v) : ¬ Passive h := by
  generalize e : node h cs = t at s
  cases s with
  | @fixR k a b xs _ _ _ =>
    have p : RecursiveHead (apps (fix k a b) xs) := .apps_of .fix _
    exact RecursiveHead.active (e.symm ▸ p)
  | @groupR ds i _ _ _ xs _ _ _ _ =>
    have p : RecursiveHead (apps (group ds i) xs) := .apps_of .group _
    exact RecursiveHead.active (e.symm ▸ p)
  | _ => cases e; exact id

theorem passive_sn {h : Head} (p : Passive h) (a : ∀ e ∈ cs, SN r e.2) :
    SN r (node h cs) := sn_node _ _ a fun _ s => False.elim (s.active p)

theorem var_sn (i) : SN r (var i) := by
  constructor
  intro y red
  cases red with
  | root s =>
    generalize e : var i = t at s
    cases s with
    | @fixR k a b xs _ _ _ =>
      have p : RecursiveHead (apps (fix k a b) xs) := .apps_of .fix _
      rw [← e] at p; cases p
    | @groupR ds i _ _ _ xs _ _ _ _ =>
      have p : RecursiveHead (apps (group ds i) xs) := .apps_of .group _
      rw [← e] at p; cases p
    | _ => cases e

theorem pi_sn (a : SN r t) (b : SN r u) : SN r (pi t u) := by
  apply passive_sn (by trivial)
  simp [plain,bindOne,a,b]

theorem lam_sn (a : SN r t) (b : SN r u) : SN r (lam t u) := by
  apply passive_sn (by trivial)
  simp [plain,bindOne,a,b]

inductive Ordinary (r : Rules) : Term → Term → Prop where
  | beta (a b x) : Ordinary r (app (lam a b) x) (inst b x)
  | zeta (a x b) : Ordinary r (letE a x b) (inst b x)
  | delta {f b} : r.unfoldDef f = some b → Ordinary r (const f) b
  | iota {f ps params m name fields bs t} :
      r.parameters f = some params.length →
      bs.find? (fun b : Branch => b.1 == name) = some (name,List.length fields,t) →
      Ordinary r (casesOn f ps m (apps (ctor f name) (params ++ fields)) bs)
        (subst (replace fields) t)
  | intR {op xs v} : r.computeZ op xs = some v → Ordinary r (intOp op xs) v
  | strRefl (x) : Ordinary r (strOp .eq [x,x]) (ctor "Bool" "True")
  | strR {op xs v} : r.computeStr op xs = some v → Ordinary r (strOp op xs) v

theorem Root.split (s : Root r t v) : RecursiveHead t ∨ Ordinary r t v := by
  cases s with
  | beta => exact .inr (.beta _ _ _)
  | zeta => exact .inr (.zeta _ _ _)
  | delta h => exact .inr (.delta h)
  | iota h b => exact .inr (.iota h b)
  | intR h => exact .inr (.intR h)
  | strRefl => exact .inr (.strRefl _)
  | strR h => exact .inr (.strR h)
  | fixR => exact .inl (.apps_of .fix _)
  | groupR => exact .inl (.apps_of .group _)

theorem Step.appInv {f x} (s : Step r (app f x) v) :
    (RecursiveHead f ∧ Root r (app f x) v) ∨ (∃ a b, f = lam a b ∧ v = inst b x) ∨
    (∃ g, Step r f g ∧ v = app g x) ∨ (∃ y, Step r x y ∧ v = app f y) := by
  rcases s.nodeInv with root | ⟨ds,rfl,red⟩
  · rcases root.split with recH | o
    · cases recH; exact .inl ⟨by assumption,root⟩
    · cases o; exact .inr (.inl ⟨_,_,rfl,rfl⟩)
  · right; right
    cases red with
    | head h => exact .inl ⟨_,h,rfl⟩
    | tail a =>
      cases a with
      | head h => exact .inr ⟨_,h,rfl⟩
      | tail b => cases b

theorem Step.lamInv {a b} (s : Step r (lam a b) v) :
    (∃ c, Step r a c ∧ v = lam c b) ∨ (∃ d, Step r b d ∧ v = lam a d) := by
  rcases s.nodeInv with root | ⟨ds,rfl,red⟩
  · exact False.elim (root.active trivial)
  · cases red with
    | head h => exact .inl ⟨_,h,rfl⟩
    | tail a =>
      cases a with
      | head h => exact .inr ⟨_,h,rfl⟩
      | tail b => cases b

theorem Step.letInv {a x b} (s : Step r (letE a x b) v) :
    v = inst b x ∨ (∃ c, Step r a c ∧ v = letE c x b) ∨
    (∃ y, Step r x y ∧ v = letE a y b) ∨ (∃ d, Step r b d ∧ v = letE a x d) := by
  rcases s.nodeInv with root | ⟨ds,rfl,red⟩
  · rcases root.split with recH | o
    · cases recH
    · cases o; exact .inl rfl
  · right
    cases red with
    | head h => exact .inl ⟨_,h,rfl⟩
    | tail p =>
      right
      cases p with
      | head h => exact .inl ⟨_,h,rfl⟩
      | tail q =>
        cases q with
        | head h => exact .inr ⟨_,h,rfl⟩
        | tail w => cases w

theorem Output.sn (o : Output) : SN r o.term := by
  cases o <;> exact passive_sn trivial (by simp)

theorem primitive_sn {e : Registry} {δ strings} {h : Head}
    (hp : (∃ op, h = .intOp op) ∨ (∃ op, h = .strOp op))
    (a : ∀ x ∈ cs, SN (e.rules δ strings) x.2) : SN (e.rules δ strings) (node h cs) := by
  apply sn_node h cs a
  intro ds v _ root
  rcases hp with ⟨op,rfl⟩ | ⟨op,rfl⟩ <;> rcases root.split with recH | o
  · cases recH
  · cases o with
    | intR ok =>
      obtain ⟨_,w,rfl⟩ := primitive_result (fn := integer) ok
      exact w.sn
  · cases recH
  · cases o with
    | strRefl => exact passive_sn trivial (by simp)
    | strR ok =>
      obtain ⟨_,w,rfl⟩ := primitive_result (fn := strings) ok
      exact w.sn

end Tautic.Kernel
