import Tautic.KernelElimination

namespace Tautic.Kernel
open Term

def selves (ds : List Member) := (List.range ds.length).map (group ds)

inductive Block : Term → Nat → Term → Prop where
  | single (k a b) : Block (fix k a b) k (inst b (fix k a b))
  | many {ds i k a b} : ds[i]? = some (k,a,b) →
      Block (group ds i) k (subst (replace (selves ds)) b)

variable {r : Rules} {h b v x : Term} {k : Nat} {xs : Terms}

def Bare : Term → Prop
  | .node .app _ => False
  | _ => True

theorem Block.bare (p : Block h k b) : Bare h := by cases p <;> trivial

theorem apps_inj {g ys} (a : Bare h) (c : Bare g)
    (eq : apps h xs = apps g ys) : h = g ∧ xs = ys := by
  induction xs using snoc generalizing ys with
  | nil =>
    induction ys using snoc with
    | nil => exact ⟨eq,rfl⟩
    | last ys y _ =>
      rw [apps_snoc] at eq
      change h = _ at eq
      rw [eq] at a; contradiction
  | last xs x ih =>
    rw [apps_snoc] at eq
    induction ys using snoc with
    | nil =>
      change _ = g at eq
      rw [← eq] at c; contradiction
    | last ys y _ =>
      rw [apps_snoc] at eq
      simp only [app,node.injEq,List.cons.injEq,plain,Prod.mk.injEq,true_and,and_true] at eq
      obtain ⟨rfl,rfl⟩ := ih eq.1
      rw [eq.2]
      exact ⟨rfl,rfl⟩

theorem Block.unique {l c} (p : Block h k b) (q : Block h l c) : k = l ∧ b = c := by
  cases p with
  | single => cases q; exact ⟨rfl,rfl⟩
  | @many ds i k a body sel =>
    generalize e : group ds i = t at q
    cases q with
    | single => cases e
    | @many es j l a' body' sel' =>
      simp only [group,node.injEq,Head.group.injEq] at e
      obtain ⟨⟨names,rfl⟩,esame⟩ := e
      have eq : ds = es := by
        generalize ds.length = n at esame
        generalize es.length = m at esame
        clear sel sel'
        induction ds generalizing es with
        | nil => simpa using names.symm
        | cons y ds ih =>
          cases es with
          | nil => simp at names
          | cons z es =>
            rcases y with ⟨k,a,b⟩
            rcases z with ⟨l,c,d⟩
            simp only [List.map_cons,List.cons.injEq] at names
            simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq,
              plain,Prod.mk.injEq,true_and] at esame
            obtain ⟨rfl,⟨_,rfl⟩,eq⟩ := esame
            rw [names.1,ih names.2 eq]
      subst es
      rw [sel] at sel'
      cases sel'
      exact ⟨rfl,rfl⟩

theorem Block.unfold_step (p : Block h k b) (arg : xs[k]? = some x) (c : Constructor x) :
    Root r (apps h xs) (apps b xs) := by
  cases p with
  | single => exact .fixR arg c
  | many sel => exact .groupR sel arg c

theorem Block.root_inv (p : Block h k b) (red : Root r (apps h xs) v) :
    v = apps b xs ∧ ∃ x, xs[k]? = some x ∧ Constructor x := by
  generalize e : apps h xs = t at red
  cases red with
  | @fixR k' a body ys y sel c =>
    obtain ⟨eq,rfl⟩ := apps_inj p.bare (by trivial) e
    rw [eq] at p
    obtain ⟨rfl,rfl⟩ := p.unique (.single _ _ _)
    exact ⟨rfl,_,sel,c⟩
  | @groupR ds i k' a body ys y atI sel c =>
    obtain ⟨eq,rfl⟩ := apps_inj p.bare (by trivial) e
    rw [eq] at p
    obtain ⟨rfl,rfl⟩ := p.unique (.many atI)
    exact ⟨rfl,_,sel,c⟩
  | beta =>
    induction xs using snoc with
    | nil => cases p <;> cases e
    | last xs x _ =>
      rw [apps_snoc] at e
      simp only [app,node.injEq,List.cons.injEq,plain,Prod.mk.injEq,true_and,and_true] at e
      have d := e.1
      clear e
      induction xs using snoc with
      | nil => cases p <;> cases d
      | last _ _ _ => rw [apps_snoc] at d; cases d
  | _ =>
    induction xs using snoc with
    | nil => cases p <;> cases e
    | last _ _ _ => rw [apps_snoc] at e; cases e

theorem Block.recursive (p : Block h k b) (xs : Terms) : RecursiveHead (apps h xs) := by
  apply RecursiveHead.apps_of
  cases p with
  | single => exact .fix
  | many => exact .group

theorem selected_lt (h : xs[k]? = some x) : k < xs.length := by
  apply Nat.lt_of_not_ge
  intro p
  rw [List.getElem?_eq_none p] at h
  cases h

theorem Block.ready (p : Block h k b) (sel : xs[k]? = some x)
    (ys : Terms) (u v) (red : Root r (app (apps (apps h xs) ys) u) v) :
    ∃ g, Step r (apps (apps h xs) ys) g ∧ v = app g u := by
  have assoc (g) : apps (apps g xs) ys = apps g (xs ++ ys) := by simp [apps,List.foldl_append]
  rw [assoc,← apps_snoc] at red
  obtain ⟨rfl,y,e,c⟩ := p.root_inv red
  have lt := selected_lt sel
  have m : (xs ++ ys)[k]? = some x := by rw [List.getElem?_append_left lt,sel]
  rw [List.getElem?_append_left (by simp; omega),m] at e
  cases e
  rw [assoc,apps_snoc]
  exact ⟨_,.root (p.unfold_step m c),rfl⟩

theorem Block.neutral (p : Block h k b) (sel : xs[k]? = some x)
    {d} (arg : Data r d x) : Neutral r (apps h xs) := by
  refine ⟨?_,.inr (p.ready sel),(p.recursive xs).not_data,?_⟩
  · intro a b eq
    have q := p.recursive xs
    rw [eq] at q
    cases q
  by_cases red : ∃ u, Step r x u
  · obtain ⟨u,s⟩ := red
    right
    clear arg
    induction xs using snoc with
    | nil => simp at sel
    | last xs y ih =>
      rw [apps_snoc]
      by_cases lt : k < xs.length
      · rw [List.getElem?_append_left lt] at sel
        obtain ⟨g,hg⟩ := ih sel
        exact ⟨_,hg.left y⟩
      · have le := selected_lt sel
        simp only [List.length_append,List.length_cons,List.length_nil] at le
        rw [show k = xs.length by omega,List.getElem?_concat_length] at sel
        cases sel; exact ⟨_,s.right _⟩
  · rcases arg.canonical .refl (fun s => red ⟨_,s⟩) with free | c
    · exact .inl (.guard _ _ (List.mem_of_getElem? sel) free)
    · exact .inr ⟨_,.root (p.unfold_step sel c)⟩

theorem Block.step_inv (p : Block h k b) (s : Step r (apps h xs) v) :
    (v = apps b xs ∧ ∃ x, xs[k]? = some x ∧ Constructor x) ∨
    (∃ g, Step r h g ∧ v = apps g xs) ∨
    ∃ ys, EdgeRed r (xs.map plain) (ys.map plain) ∧ v = apps h ys := by
  induction xs using snoc generalizing v with
  | nil => exact .inr (.inl ⟨_,s,rfl⟩)
  | last xs y ih =>
    rw [apps_snoc] at s
    rcases s.appInv with ⟨_,root⟩ | ⟨_,_,e,_⟩ | ⟨g,q,rfl⟩ | ⟨z,q,rfl⟩
    · rw [← apps_snoc] at root; exact .inl (p.root_inv root)
    · have a := p.recursive xs
      rw [e] at a; cases a
    · rcases ih q with ⟨rfl,x,sel,c⟩ | ⟨head,sh,rfl⟩ | ⟨ys,e,rfl⟩
      · exact .inl ⟨(apps_snoc _ _ _).symm,x,by
          rw [List.getElem?_append_left (selected_lt sel),sel],c⟩
      · exact .inr (.inl ⟨_,sh,(apps_snoc _ _ _).symm⟩)
      · suffices ∀ {a c}, EdgeRed r a c → EdgeRed r (a ++ [plain y]) (c ++ [plain y]) by
          right; right; refine ⟨ys ++ [y],?_,(apps_snoc _ _ _).symm⟩
          simpa using this e
        intro a c e
        induction e with
        | head u => exact .head u
        | tail _ u => exact .tail u
    · right; right; refine ⟨xs ++ [z],?_,(apps_snoc _ _ _).symm⟩
      rw [List.map_append,List.map_append]
      exact .atPos _ 0 [] q

end Tautic.Kernel
