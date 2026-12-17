import Tautic.QuasiRegular

namespace Tautic.Dependent.Quasi

inductive Interp : Code → Dom → Prop where
  | formula {a} : Formula a → Interp a any
  | data {a X n} : U n a X → Interp a X

def Is (t a : Code) := ∃ X, Interp a X ∧ X t

variable {a b c t x f : Code} {X Y : Dom} {i j : SortK}

theorem Interp.unique (u : Interp a X) (v : Interp a Y) : X = Y := by
  cases u with
  | formula p =>
    cases v with
    | formula => rfl
    | data q => exact False.elim (q.disjoint p)
  | data p =>
    cases v with
    | formula q => exact False.elim (p.disjoint q)
    | data q => exact p.functional q

theorem Interp.reflect (u : Interp a X) : X (generic a) := by
  cases u with
  | formula => trivial
  | data h => exact h.witness

theorem Interp.test (u : Interp a X) (p : Is t a) : X t := by
  obtain ⟨Y,v,h⟩ := p
  rw [u.unique v]
  exact h

theorem sortInterp (i) : Interp (sort i) (El i) := by
  cases i with
  | prop => exact .data (n := 0) .prop
  | type i => exact .data (higher (Nat.lt_succ_self i))

theorem sorted (h : Is t (sort i)) : El i t := (sortInterp i).test h

theorem Is.form (h : Is t (sort i)) : ∃ X, Interp t X := by
  have e := sorted h
  cases i with
  | prop => exact ⟨_,.formula e⟩
  | type n =>
    obtain ⟨_,p⟩ := e
    exact ⟨_,.data p⟩

theorem isSort (i) : Is (sort i) (sort (next i)) := by
  refine ⟨_,sortInterp _,?_⟩
  cases i with
  | prop => exact ⟨_,.prop⟩
  | type i => exact ⟨_,higher (Nat.lt_succ_self _)⟩

theorem Is.cumul (h : Is t (sort i)) (l : leq i j) : Is t (sort j) := by
  have e := sorted h
  cases i <;> cases j <;> simp [leq] at l
  · exact h
  · obtain ⟨_,p⟩ := e
    exact ⟨_,sortInterp _,_,p.raise l⟩

theorem isPi (p : Is a (sort i)) (q : ∀ x, Is x a → Is (plug b x) (sort j)) :
    Is (pi a b) (sort (piSort i j)) := by
  refine ⟨_,sortInterp _,?_⟩
  have u := sorted p
  cases j with
  | prop =>
    obtain ⟨_,k⟩ := p.form
    have h := Formula.all (sorted (q _ ⟨_,k,k.reflect⟩))
    cases i <;> exact h
  | type m =>
    cases i with
    | prop =>
      have l (x) (_ : any x) : Types m (plug b x) :=
        sorted (q x ⟨_,.formula u,trivial⟩)
      unfold Types at l
      exact ⟨_,.proof u (fun x h => Classical.choose_spec (l x h))⟩
    | type n =>
      obtain ⟨A,k⟩ := u
      have l (x) (h : A x) : Types (max n m) (plug b x) := by
        obtain ⟨_,e⟩ := sorted (q x ⟨_,.data k,h⟩)
        exact ⟨_,e.raise (Nat.le_max_right _ _)⟩
      unfold Types at l
      exact ⟨_,.data (k.raise (Nat.le_max_left n m)) (fun x h => Classical.choose_spec (l x h))⟩

theorem DomAt.interp {n} (h : DomAt n a X) : Interp a X := by
  rcases h with ⟨p,rfl⟩ | p
  · exact .formula p
  · exact .data p

theorem isLam (p : Is (pi a b) (sort i)) (q : ∀ x, Is x a → Is (app f x) (plug b x)) :
    Is f (pi a b) := by
  obtain ⟨_,h⟩ := p.form
  refine ⟨_,h,?_⟩
  cases h with
  | formula => trivial
  | data u =>
    obtain ⟨A,B,k,r,rfl⟩ := u.pi_inv
    intro x hx
    exact (Interp.data (r x hx)).test (q x ⟨_,k.interp,hx⟩)

theorem Is.apply (h : Is f (pi a b)) (p : Is x a) (d : Is a (sort i))
    (q : ∀ y, Is y a → Is (plug b y) (sort j)) :
    Is (app f x) (plug b x) := by
  obtain ⟨_,k,e⟩ := h
  cases k with
  | formula hp =>
    have v := hp.prod
    obtain ⟨_,u⟩ := d.form
    cases j with
    | prop => exact ⟨_,.formula (sorted (q x p)), trivial⟩
    | type =>
      obtain ⟨_,w⟩ := sorted (q _ ⟨_,u,u.reflect⟩)
      exact False.elim (w.disjoint v)
  | data u =>
    obtain ⟨_,_,r,s,rfl⟩ := u.pi_inv
    have xp := r.interp.test p
    exact ⟨_,.data (s _ xp),e x xp⟩

end Tautic.Dependent.Quasi
