import Tautic.KernelReduction

namespace Tautic.Kernel
open Term

theorem rr (t : Term) (ρ τ : Ren) : rename ρ (rename τ t) = rename (ρ ∘ τ) t := by
  induction t using structural generalizing ρ τ with
  | v => rfl
  | n h cs ih =>
    have law (k) : up k ρ ∘ up k τ = up k (ρ ∘ τ) := by
      funext i
      by_cases hi : i < k <;> simp [up, hi] <;> omega
    rw [ren_node, ren_node, List.map_map, ren_node]
    congr 1
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply, ih e he, law]

theorem rs (t : Term) (ρ : Ren) (σ : Sub) :
    rename ρ (subst σ t) = subst (rename ρ ∘ σ) t := by
  induction t using structural generalizing ρ σ with
  | v => rfl
  | n h cs ih =>
    have law (k) : rename (up k ρ) ∘ lift k σ = lift k (rename ρ ∘ σ) := by
      funext i
      by_cases hi : i < k
      · simp [lift, hi, rename, transform, up]
      · have com : up k ρ ∘ (· + k) = (· + k) ∘ ρ := by funext j; simp [up]; omega
        simp [lift, hi, rr, com]
    rw [sub_node, ren_node, List.map_map, sub_node]
    congr 1
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply, ih e he, law]

theorem sub_shift (k : Nat) (σ : Sub) (t : Term) :
    subst (lift k σ) (rename (· + k) t) = rename (· + k) (subst σ t) := by
  rw [sr,rs]
  congr 1
  funext i
  simp [lift]; omega

theorem ss (t : Term) (σ τ : Sub) :
    subst σ (subst τ t) = subst (subst σ ∘ τ) t := by
  induction t using structural generalizing σ τ with
  | v => rfl
  | n h cs ih =>
    have law (k) : subst (lift k σ) ∘ lift k τ = lift k (subst σ ∘ τ) := by
      funext i
      by_cases hi : i < k
      · simp [lift, hi, subst, transform]
      · simp [lift, hi, sub_shift]
    rw [sub_node, sub_node, List.map_map, sub_node]
    congr 1
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply, ih e he, law]

theorem replace_outside (xs : Terms) (i : Nat) :
    replace xs (i + xs.length) = var i := by
  simp [replace]

theorem replace_shift (xs : Terms) (t : Term) :
    subst (replace xs) (rename (· + xs.length) t) = t := by
  rw [sr,show replace xs ∘ (· + xs.length) = var by funext i; exact replace_outside xs i,subst_id]

theorem sub_replace (σ : Sub) (xs : Terms) (b : Term) :
    subst σ (subst (replace xs) b) =
      subst (replace (xs.map (subst σ))) (subst (lift xs.length σ) b) := by
  rw [ss,ss]
  congr 1
  funext i
  by_cases hi : i < xs.length
  · simp [lift,hi,subst,transform,replace]
  · have outside : replace xs i = var (i - xs.length) := by
      conv => lhs; arg 2; rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hi)]
      exact replace_outside xs _
    have cancel := replace_shift (xs.map (subst σ)) (σ (i-xs.length))
    rw [List.length_map] at cancel
    simp [lift, hi, outside, cancel]
    rfl

theorem sub_inst (σ : Sub) (b x : Term) :
    subst σ (inst b x) = inst (subst (lift 1 σ) b) (subst σ x) :=
  sub_replace σ [x] b

theorem agrees_under {σ τ : Sub} {d : Nat} (eq : ∀ i < d, σ i = τ i) (k) :
    ∀ i < d + k, lift k σ i = lift k τ i := by
  intro i hi
  by_cases h : i < k
  · simp [lift,h]
  · simp [lift,h,eq _ (show i - k < d by omega)]

theorem sub_agrees (t : Term) {d} (ht : inScope d t) {σ τ : Sub}
    (eq : ∀ i < d, σ i = τ i) : subst σ t = subst τ t := by
  induction t using structural generalizing σ τ d with
  | v i => exact eq i (by simpa [inScope] using ht)
  | n h cs ih =>
    rw [inScope] at ht
    rw [sub_node,sub_node]
    congr 1
    apply List.map_congr_left
    intro e he
    rw [ih e he (ht e he) (agrees_under eq _)]

theorem sub_closed {t : Term} (h : inScope 0 t) (σ) : subst σ t = t :=
  (sub_agrees t h (σ := σ) (τ := var) (by intro i hi; omega)).trans (subst_id t)

theorem sub_app (σ f x) : subst σ (app f x) = app (subst σ f) (subst σ x) := by
  simp [app,sub_node,lift_zero,plain]

theorem sub_apps (σ f xs) : subst σ (apps f xs) = apps (subst σ f) (xs.map (subst σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    change subst σ (apps (app f x) xs) = apps (app _ _) _
    rw [ih,sub_app]

def subBranch (σ : Sub) (b : Branch) : Branch :=
  (b.1,b.2.1,subst (lift b.2.1 σ) b.2.2)

theorem sub_cases (σ f ps m s bs) :
    subst σ (casesOn f ps m s bs) =
      casesOn f (ps.map (subst σ)) (subst σ m) (subst σ s) (bs.map (subBranch σ)) := by
  simp [casesOn, sub_node, List.map_map, Function.comp_def, subBranch, plain, lift_zero]

theorem sub_find (σ : Sub) (bs : List Branch) (n : String) :
    (bs.map (subBranch σ)).find? (fun b => b.1 == n) =
    (bs.find? (fun b => b.1 == n)).map (subBranch σ) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.find?_cons,List.find?_cons]
    by_cases h : b.1 == n <;> simp [show (subBranch σ b).1 = b.1 by rfl,h,ih]

def subMember (σ : Sub) (k : Nat) (d : Member) : Member :=
  (d.1,subst σ d.2.1,subst (lift k σ) d.2.2)

theorem sub_group (σ ds i) : subst σ (group ds i) =
    group (ds.map (subMember σ ds.length)) i := by
  simp [group,sub_node,List.map_map, Function.comp_def, subMember, plain, lift_zero,
    List.map_flatMap, List.flatMap_map]

theorem sub_fix (σ i a b) :
    subst σ (fix i a b) = fix i (subst σ a) (subst (lift 1 σ) b) := by
  simp [fix, sub_node, plain, bindOne, lift_zero]

theorem Constructor.sub {x} (h : Constructor x) (σ : Sub) : Constructor (subst σ x) := by
  obtain ⟨f,n,xs,rfl⟩ := h
  rw [sub_apps]
  exact ⟨f,n,_,rfl⟩

-- Primitive rules must commute with simultaneous substitution. In particular,
-- evaluation shortcuts on a *variable* cannot be imported as literal rules.
structure Stable (r : Rules) : Prop where
  closed : ∀ {f t}, r.unfoldDef f = some t → inScope 0 t
  z : ∀ {op xs v}, r.computeZ op xs = some v → ∀ σ,
    r.computeZ op (xs.map (subst σ)) = some (subst σ v)
  str : ∀ {op xs v}, r.computeStr op xs = some v → ∀ σ,
    r.computeStr op (xs.map (subst σ)) = some (subst σ v)

variable {r : Rules} {t u : Term}

theorem Root.sub (ok : Stable r) (red : Root r t u) (σ : Sub) :
    Root r (subst σ t) (subst σ u) := by
  cases red with
  | beta a b x =>
    rw [sub_app,sub_inst]
    have h : subst σ (lam a b) = lam (subst σ a) (subst (lift 1 σ) b) := by
      simp [lam,sub_node,lift_zero,plain,bindOne]
    rw [h]
    exact .beta _ _ _
  | zeta a x b =>
    rw [sub_inst]
    have h : subst σ (letE a x b) = letE (subst σ a) (subst σ x) (subst (lift 1 σ) b) := by
      simp [letE,sub_node,lift_zero,plain,bindOne]
    rw [h]
    exact .zeta _ _ _
  | delta h => rw [sub_closed (ok.closed h)]; exact .delta h
  | @iota f ps params m name fields bs body ar found =>
    rw [sub_cases, sub_apps, List.map_append, sub_replace]
    apply Root.iota (params := params.map (subst σ)) (fields := fields.map (subst σ))
    · simpa using ar
    · rw [sub_find, found, List.length_map]; rfl
  | fixR h c =>
    rw [sub_apps,sub_apps,sub_inst,sub_fix]
    exact .fixR (by rw [List.getElem?_map,h]; rfl) (c.sub σ)
  | @groupR ds i k a b xs x sel h c =>
    rw [sub_apps,sub_group,sub_apps,sub_replace,List.length_map,List.length_range]
    have bodies :
        ((List.range ds.length).map (group ds)).map (subst σ) =
        (List.range (ds.map (subMember σ ds.length)).length).map
          (group (ds.map (subMember σ ds.length))) := by
      simp [List.map_map,Function.comp_def,sub_group]
    rw [bodies]
    exact .groupR (k := k) (a := subst σ a) (by rw [List.getElem?_map,sel]; rfl)
      (by rw [List.getElem?_map,h]; rfl) (c.sub σ)
  | @intR op xs v h =>
    have eq : subst σ (intOp op xs) = intOp op (xs.map (subst σ)) := by
      simp [intOp,sub_node,List.map_map,Function.comp_def,plain,lift_zero]
    rw [eq]; exact .intR (ok.z h σ)
  | strRefl x =>
    have eq : subst σ (strOp .eq [x,x]) = strOp .eq [subst σ x,subst σ x] := by
      simp [strOp,sub_node,plain,lift_zero]
    rw [eq]
    exact .strRefl _
  | @strR op xs v h =>
    have eq : subst σ (strOp op xs) = strOp op (xs.map (subst σ)) := by
      simp [strOp,sub_node,List.map_map,Function.comp_def,plain,lift_zero]
    rw [eq]; exact .strR (ok.str h σ)

theorem Step.sub (ok : Stable r) (red : Step r t u) (σ : Sub) :
    Step r (subst σ t) (subst σ u) := by
  induction red generalizing σ with
  | root h => exact .root (h.sub ok σ)
  | under h l k rs _ ih =>
    simp only [sub_node,List.map_append,List.map_cons]
    exact .under h _ k _ (ih (lift k σ))

theorem sn_of_sub (ok : Stable r) (σ : Sub) (sn : SN r (subst σ t)) : SN r t := by
  generalize e : subst σ t = y at sn
  induction sn generalizing t with
  | intro y _ ih =>
    subst y
    exact .intro _ fun u h => ih _ (Step.sub ok h σ) rfl

theorem rename_as_sub (t : Term) (ρ : Ren) : rename ρ t = subst (var ∘ ρ) t := by
  rw [← sr, subst_id]

theorem Step.ren (ok : Stable r) (h : Step r t u) (ρ : Ren) :
    Step r (rename ρ t) (rename ρ u) := by
  rw [rename_as_sub,rename_as_sub]
  exact h.sub ok _

theorem Steps.ren (ok : Stable r) (h : Steps r t u) (ρ : Ren) :
    Steps r (rename ρ t) (rename ρ u) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .tail ih (s.ren ok ρ)

theorem steps_map {σ τ : Sub} (h : Head) (l cs : Edges)
    (eq : ∀ e ∈ cs, Steps r (subst (lift e.1 σ) e.2) (subst (lift e.1 τ) e.2)) :
    Steps r (node h (l ++ cs.map fun e => (e.1,subst (lift e.1 σ) e.2)))
      (node h (l ++ cs.map fun e => (e.1,subst (lift e.1 τ) e.2))) := by
  induction cs generalizing l with
  | nil => exact .refl
  | cons e cs ih =>
    simp only [List.map_cons]
    refine (stepsUnder (eq e (by simp)) h l e.1 _).trans ?_
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      ih (l ++ [(e.1,subst (lift e.1 τ) e.2)]) (fun y hy => eq y (by simp [hy]))

theorem sub_steps (ok : Stable r) (b : Term) {σ τ : Sub}
    (s : ∀ i, Steps r (σ i) (τ i)) : Steps r (subst σ b) (subst τ b) := by
  induction b using structural generalizing σ τ with
  | v i => exact s i
  | n h cs ih =>
    rw [sub_node,sub_node]
    apply steps_map h [] cs
    intro e he
    apply ih e he
    intro i
    by_cases hi : i < e.1
    · simp only [lift,hi,↓reduceIte]; exact .refl
    · simp only [lift,hi,↓reduceIte]; exact (s _).ren ok _

theorem steps_inst (ok : Stable r) (b : Term) (s : Steps r t u) :
    Steps r (inst b t) (inst b u) := by
  apply sub_steps ok
  intro i
  cases i with
  | zero => exact s
  | succ i =>
    simp only [replace,List.reverse_cons,List.reverse_nil,List.nil_append,List.getElem?_cons_succ]
    exact .refl

end Tautic.Kernel
