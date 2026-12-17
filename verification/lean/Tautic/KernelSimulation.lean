import Tautic.KernelTranslate

namespace Tautic.Kernel
open Term

variable {r : Rules} {t u v x y : Term}

theorem Plus.one (h : Step r t u) : Plus r t u := ⟨u,h,.refl⟩

theorem Plus.under (h : Plus r t u) (tag : Head) (l : Edges) (k : Nat) (rs : Edges) :
    Plus r (node tag (l ++ (k,t)::rs)) (node tag (l ++ (k,u)::rs)) := by
  obtain ⟨_,p,q⟩ := h
  exact ⟨_,.under tag l k rs p,stepsUnder q tag l k rs⟩

theorem Plus.left (h : Plus r t u) (x) : Plus r (app t x) (app u x) :=
  h.under .app [] 0 [plain x]

theorem Plus.right (f) (h : Plus r t u) : Plus r (app f t) (app f u) :=
  h.under .app [plain f] 0 []

theorem Plus.seq (p : Plus r t u) (q : Plus r u v) : Plus r t v := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,c,d⟩ := q
  exact ⟨_,a,(b.tail c).trans d⟩

theorem Tr.not_rec (h : Tr r t u) : ¬ RecursiveHead t := by
  induction h <;> intro p <;> cases p
  case app.more ih _ q => exact ih q

theorem inv_two {tag : Head} (pass : Passive tag) {a b}
    (s : Step r (node tag [plain a,bindOne b]) v) :
    (∃ c, Step r a c ∧ v = node tag [plain c,bindOne b]) ∨
    (∃ d, Step r b d ∧ v = node tag [plain a,bindOne d]) := by
  rcases s.nodeInv with root | ⟨ds,rfl,q⟩
  · exact False.elim (root.active pass)
  · cases q with
    | head a => exact .inl ⟨_,a,rfl⟩
    | tail b =>
      cases b with
      | head red => exact .inr ⟨_,red,rfl⟩
      | tail u => cases u

theorem empty_inv {m} (s : Step r (elimEmpty m x) u) :
    (∃ n, Step r m n ∧ u = elimEmpty n x) ∨
    (∃ y, Step r x y ∧ u = elimEmpty m y) := by
  rcases s.nodeInv with root | ⟨ds,rfl,q⟩
  · obtain ⟨_,_,⟨_,_,_,_,p⟩,_⟩ := Root.case_iff.mp root
    cases p
  · cases q with
    | head a => exact .inl ⟨_,a,rfl⟩
    | tail b =>
      cases b with
      | head red => exact .inr ⟨_,red,rfl⟩
      | tail u => cases u

theorem Tr.simulate (h : Tr r t u) (s : Step r t v) : ∃ y, Tr r v y ∧ Plus r u y := by
  induction h generalizing v with
  | var => exact False.elim (no_var_step _ s)
  | sort | empty =>
    rcases s.nodeInv with root | ⟨_,_,edge⟩
    · exact False.elim (root.active trivial)
    · cases edge
  | pi a b p q =>
    rcases inv_two (by trivial) s with ⟨_,step,rfl⟩ | ⟨_,step,rfl⟩
    · obtain ⟨_,c,h⟩ := p step
      exact ⟨_,.pi c b,h.under .pi [] 0 [_]⟩
    · obtain ⟨_,d,h⟩ := q step
      exact ⟨_,.pi a d,h.under .pi [_] 1 []⟩
  | lam a b p q =>
    rcases s.lamInv with ⟨_,step,rfl⟩ | ⟨_,step,rfl⟩
    · obtain ⟨_,c,h⟩ := p step
      exact ⟨_,.lam c b,h.under .lam [] 0 [_]⟩
    · obtain ⟨_,d,h⟩ := q step
      exact ⟨_,.lam a d,h.under .lam [_] 1 []⟩
  | app f x p q =>
    rcases s.appInv with ⟨recH,_⟩ | ⟨a,b,eq,rfl⟩ | ⟨_,step,rfl⟩ | ⟨_,step,rfl⟩
    · exact False.elim (f.not_rec recH)
    · subst_vars
      cases f with
      | lam _ body => exact ⟨_,body.instantiate x,.one (.root (.beta _ _ _))⟩
    · obtain ⟨_,c,h⟩ := p step
      exact ⟨_,.app c x,h.left _⟩
    · obtain ⟨_,d,h⟩ := q step
      exact ⟨_,.app f d,h.right _⟩
  | @letE a a' x x' b b' ta tx tb p q z =>
    rcases s.letInv with rfl | ⟨_,step,rfl⟩ | ⟨_,step,rfl⟩ | ⟨_,step,rfl⟩
    · exact ⟨_,tb.instantiate tx,.one (.root (.beta _ _ _))⟩
    · obtain ⟨_,c,h⟩ := p step
      exact ⟨_,.letE c tx tb,(h.under .lam [] 0 [bindOne b']).left _⟩
    · obtain ⟨_,d,h⟩ := q step
      exact ⟨_,.letE ta d tb,h.right _⟩
    · obtain ⟨_,d,h⟩ := z step
      exact ⟨_,.letE ta tx d,(h.under .lam [plain a'] 1 []).left _⟩
  | @delta f a b b' look _ _ tb _ =>
    rcases s.nodeInv with root | ⟨_,_,edge⟩
    · rcases root.split with recH | reg
      · cases recH
      · cases reg with
        | delta p =>
          rw [look] at p; cases p
          exact ⟨_,tb,.one (.root (.beta a (Term.var 0) b'))⟩
    · cases edge
  | @elim m m' x x' tm tx p q =>
    rcases empty_inv s with ⟨_,step,rfl⟩ | ⟨_,step,rfl⟩
    · obtain ⟨_,c,h⟩ := p step
      exact ⟨_,.elim c tx,(h.left _).right _⟩
    · obtain ⟨y,d,h⟩ := q step
      exact ⟨_,.elim tm d,(h.left (Kernel.app m' x')).seq ((h.right m').right y)⟩

theorem Tr.reflect (h : Tr r t u) (sn : SN r u) : SN r t := by
  have a : Acc (fun y x => Relation.TransGen (fun a b => Step r b a) y x) u := by
    exact sn.transGen
  clear sn
  induction a generalizing t with
  | intro u _ ih =>
    constructor
    intro w s
    obtain ⟨y,p,m,h1,h2⟩ := h.simulate s
    apply ih y _ p
    clear p
    induction h2 with
    | refl => exact .single h1
    | tail _ q i => exact Relation.TransGen.trans (.single q) i

end Tautic.Kernel
