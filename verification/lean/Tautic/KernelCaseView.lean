import Tautic.KernelConstructors

namespace Tautic.Kernel
open Term

variable {r : Rules} {d : DataSpec} {f : String} {ps : Terms} {s m u : Term}
    {bs : List Branch} {es : Edges}

abbrev caseEdges (ps : Terms) (m s : Term) (bs : List Branch) :=
  ps.map plain ++ [plain m,plain s] ++ bs.map Prod.snd

theorem sameList {α β : Type} {f : α → β} (inj : Function.Injective f)
    {l r : List α} (h : l.map f = r.map f) : l = r := by
  induction l generalizing r with
  | nil => simpa using h.symm
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b j =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [inj h.1,ih h.2]

theorem sameBranches {bs cs : List Branch} (names : bs.map Prod.fst = cs.map Prod.fst)
    (bodies : bs.map Prod.snd = cs.map Prod.snd) : bs = cs := by
  induction bs generalizing cs with
  | nil => simpa using names.symm
  | cons b bs ih =>
    cases cs with
    | nil => simp at names
    | cons c cs =>
      simp only [List.map_cons,List.cons.injEq] at names bodies
      rw [Prod.ext names.1 bodies.1,ih names.2 bodies.2]

theorem case_inj {g qs n t cs} (h : Kernel.casesOn f ps m s bs = Kernel.casesOn g qs n t cs) :
    f = g ∧ ps = qs ∧ m = n ∧ s = t ∧ bs = cs := by
  simp only [Kernel.casesOn,node.injEq,Head.cases.injEq,List.append_assoc,List.cons_append,
    List.nil_append] at h
  have same := List.append_inj h.2 (by simpa using h.1.2.1)
  have p : ps = qs := sameList (f := plain) (by intro a b e; exact congrArg Prod.snd e) same.1
  have q := same.2
  simp only [List.cons.injEq] at q
  exact ⟨h.1.1,p,congrArg Prod.snd q.1,congrArg Prod.snd q.2.1,sameBranches h.1.2.2 q.2.2⟩

def Hits (r : Rules) (f : String) (s : Term) (bs : List Branch) (fields : Terms) (t : Term) :=
  ∃ params name, s = apps (ctor f name) (params ++ fields) ∧
    r.parameters f = some params.length ∧
    bs.find? (fun b : Branch => b.1 == name) = some (name,fields.length,t)

theorem Root.case_iff :
    Root r (Kernel.casesOn f ps m s bs) u ↔
    ∃ fields t, Hits r f s bs fields t ∧ u = subst (replace fields) t := by
  constructor
  · intro red
    rcases red.split with recH | a
    · cases recH
    · generalize eq : Kernel.casesOn f ps m s bs = y at a
      cases a with
      | @iota g qs params n name fields cs body ar found =>
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := case_inj eq
        exact ⟨_,_,⟨params,name,rfl,ar,found⟩,rfl⟩
      | _ => cases eq
  · rintro ⟨fields,t,⟨params,name,rfl,h,p⟩,rfl⟩
    exact .iota h p

theorem parallel_find {cs : List Branch}
    (hn : bs.map Prod.fst = cs.map Prod.fst)
    (p : Parallel r (bs.map Prod.snd) (cs.map Prod.snd)) (name : String) :
    (bs.find? (fun b => b.1 == name) = none ∧ cs.find? (fun b => b.1 == name) = none) ∨
    ∃ k a b, bs.find? (fun b => b.1 == name) = some (name,k,a) ∧
      cs.find? (fun b => b.1 == name) = some (name,k,b) ∧ Steps r a b := by
  induction bs generalizing cs with
  | nil =>
    have : cs = [] := by simpa using hn.symm
    subst cs; exact .inl ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases cs with
    | nil => simp at hn
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hn
      simp only [List.map_cons] at p
      rcases x with ⟨m,k,a⟩
      rcases y with ⟨n,j,b⟩
      obtain ⟨rfl,hn⟩ := hn
      cases p with
      | cons s ps =>
        by_cases eq : m = name
        · subst m
          right; exact ⟨k,a,b,by simp,by simp,s⟩
        · simpa [List.find?_cons,eq] using ih hn ps

theorem parallel_branches (p : Parallel r (bs.map Prod.snd) es) :
    ∃ cs : List Branch, bs.map Prod.fst = cs.map Prod.fst ∧ es = cs.map Prod.snd := by
  induction bs generalizing es with
  | nil => cases p; exact ⟨[],rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨name,k,t⟩ := b
    cases p with
    | @cons _ u _ _ _ s ps =>
      obtain ⟨cs,hn,rfl⟩ := ih ps
      exact ⟨(name,k,u)::cs,by simp [hn],rfl⟩

theorem parallel_cases (p : Parallel r (caseEdges ps m s bs) es) :
    ∃ qs n t cs, ps.length = List.length qs ∧ bs.map Prod.fst = List.map Prod.fst cs ∧
      es = caseEdges qs n t cs ∧ Steps r s t ∧ Parallel r (bs.map Prod.snd) (cs.map Prod.snd) := by
  induction ps generalizing es with
  | nil =>
    cases p with
    | cons _ p =>
      cases p with
      | cons h p =>
        obtain ⟨cs,hn,rfl⟩ := parallel_branches p
        exact ⟨[],_,_,cs,rfl,hn,rfl,h,p⟩
  | cons x ps ih =>
    cases p with
    | @cons _ y _ _ _ _ p =>
      obtain ⟨qs,n,t,cs,hl,hn,rfl,h,b⟩ := ih p
      exact ⟨y::qs,n,t,cs,by simp [hl],hn,rfl,h,b⟩

end Tautic.Kernel
