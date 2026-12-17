import Tautic.KernelBranchGoals

namespace Tautic.Dependent.Link.Inductive.Branches
open Kernel Kernel.Term Source
variable {r : Rules} {M : Interpretation r} {ds : List Description} {C L : Context}
  {t a m x : Term} {xs ps : Terms} {n k : Nat} {us : List Family}

variable {F : Family} {bs : List Branch} {goals : List Goal}

def shape (b : Branch) := (b.1,b.2.1)
def expectedShape (c : CtorEntry) := (c.name,c.fields.length)

theorem match_sound (ok : Stable r) (h : ValidCtx r M C)
    (e : matchGoals C n F xs ps m x bs a = some goals) (p : goals.all (passed C n)) :
    ps.length = F.params.length ∧ bs.map shape = F.constructors.map expectedShape ∧
    (∃ idx i, Valid r C ⟨xs,x,apps (ind F.name) (ps ++ idx)⟩ ∧
      Valid r C ⟨xs,m,motiveType F ps i⟩ ∧ Valid r C (subsumes xs (resultType m idx x) a)) ∧
    ∀ (j : Nat) c b, F.constructors[j]? = some c → bs[j]? = some b →
      Valid r C (problem F xs ps m c b) := by
  unfold matchGoals at e
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨idx,_,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨i,_,e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · rename_i v
    cases e
    simp only [Bool.and_eq_true,beq_iff_eq] at v
    simp only [List.all_cons,Bool.and_eq_true] at p
    obtain ⟨s,q,u,arms⟩ := p
    refine ⟨v.1.1,v.2,⟨idx,i,passed_sound ok h s,passed_sound ok h q,passed_sound ok h u⟩,?_⟩
    intro j c b hc hb
    apply passed_sound ok h
    apply List.all_eq_true.mp arms
    apply List.mem_map.mpr
    obtain ⟨i,rfl⟩ := List.getElem?_eq_some_iff.mp hc
    obtain ⟨k,rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact ⟨_,List.mem_iff_getElem.mpr ⟨j,by rw [List.length_zip]; omega,List.getElem_zip⟩,rfl⟩
  · contradiction

def plan (reg : Registry) (C : Context) (n : Nat) : Nat → Terms → Term → Term → Option (List Goal)
  | 0, _, _, _ => none
  | k+1, xs, node .lam [(0,a),(1,b)], node .pi [(0,d),(1,y)] =>
    if a == d then plan reg C n k (xs ++ [a]) b y else none
  | _+1, xs, node (.cases f j ns) es, y => do
    let F ← reg.inductives f
    let ps := (es.take j).map Prod.snd
    match es.drop j with
    | (0,m)::(0,s)::rest =>
      let bs := ns.zip rest
      if casesOn F.name ps m s bs == node (.cases f j ns) es then
        matchGoals C n F xs ps m s bs y
      else none
    | _ => none
  | _+1, xs, t, a => some [⟨xs,t,a⟩]

def members : Term → Option (List Member)
  | node (.fix g) [(0,a),(1,b)] => some [(g,a,b)]
  | node (.group gs j) es => do
    let ms ← Reduce.unpack gs es
    if j < ms.length && group ms j == node (.group gs j) es then some ms else none
  | _ => none

def tasks (reg : Registry) (C : Context) (n : Nat) (z : Term) : Option (List Goal) := do
  let ms ← members z
  let types := ms.map (fun d => d.2.1)
  let all ← ms.mapM fun d => plan reg C n n types d.2.2 d.2.1
  return all.flatten

def accepts (reg : Registry) (C : Context) (n : Nat) (z : Term) :=
  (tasks reg C n z).any (List.all · (passed C n))

def Obligations (r : Rules) (reg : Registry) (C : Context) (n : Nat) (z : Term) :=
  ∃ ms, members z = some ms ∧ ∀ d ∈ ms, ∃ goals,
    plan reg C n n (ms.map (fun g => g.2.1)) d.2.2 d.2.1 = some goals ∧
    ∀ q ∈ goals, Valid r C q

theorem map_at {α β : Type} {f : α → Option β} {vs : List α} {ws : List β}
    (h : vs.mapM f = some ws) : ∀ x ∈ vs, ∃ y ∈ ws, f x = some y := by
  induction vs generalizing ws with
  | nil => simp
  | cons x vs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y,a,u⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,b,v⟩ := Option.bind_eq_some_iff.mp u
    cases v
    rw [List.forall_mem_cons]
    refine ⟨⟨y,by simp,a⟩,?_⟩
    intro z hz
    obtain ⟨w,l,m⟩ := ih b z hz
    exact ⟨w,List.mem_cons_of_mem _ l,m⟩

theorem obligations {reg} (ok : Stable r) (h : ValidCtx r M C)
    (p : accepts reg C n t) : Obligations r reg C n t := by
  unfold accepts at p
  cases e : tasks reg C n t with
  | none => simp [e] at p
  | some qs =>
    rw [e,Option.any_some] at p
    obtain ⟨ms,v,u⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨ws,g,w⟩ := Option.bind_eq_some_iff.mp u
    cases w
    refine ⟨ms,v,?_⟩
    intro d hd
    obtain ⟨as,l,z⟩ := map_at g d hd
    exact ⟨as,z,fun q m => passed_sound ok h
      (List.all_eq_true.mp p _ (List.mem_flatten.mpr ⟨as,l,m⟩))⟩


