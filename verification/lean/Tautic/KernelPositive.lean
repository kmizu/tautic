import Tautic.KernelGuarded
import Tautic.KernelModel

namespace Tautic.Kernel.Positive
open Tautic.Guards

/- The interpretations of non-recursive domains can depend on the preceding
   arguments. A function field projects every admissible application. -/
variable {r : Rules}

inductive Field (r : Rules) where
  | ordinary (type : Candidate r)
  | self
  | pi (dom : Candidate r) (cod : Term → Field r)

def fieldsOf (r : Rules) (d : DataSpec) : Field r → Term → Prop
  | .ordinary a, t => a.mem t
  | .self, t => Data r d t
  | .pi a b, t => SN r t ∧ ∀ x, a.mem x → fieldsOf r d (b x) (app t x)

def base (r : Rules) : Field r → Term → Prop
  | .ordinary a, t => a.mem t
  | .self, t => SN r t
  | .pi a b, t => SN r t ∧ ∀ x, a.mem x → base r (b x) (app t x)

inductive Arguments (r : Rules) : Field r → Terms → Prop where
  | self : Arguments r .self []
  | pi {a b x xs} : a.mem x → Arguments r (b x) xs → Arguments r (.pi a b) (x::xs)

variable {d : DataSpec} {a : Field r} {t u : Term}

theorem projects (h : fieldsOf r d a t) (xs : Terms) (ok : Arguments r a xs) :
    Data r d (apps t xs) := by
  induction ok generalizing t with
  | self => exact h
  | pi p _ ih => exact ih (h.2 _ p)

theorem nonrecursive (h : fieldsOf r d a t) : base r a t := by
  induction a generalizing t with
  | ordinary => exact h
  | self => exact Data.sn h
  | pi _ _ ih => exact ⟨h.1,fun x p => ih x (h.2 x p)⟩

theorem rebuild (h : base r a t) (pr : ∀ xs, Arguments r a xs → Data r d (apps t xs)) :
    fieldsOf r d a t := by
  induction a generalizing t with
  | ordinary => exact h
  | self => exact pr [] .self
  | pi _ _ ih =>
    exact ⟨h.1,fun x p => ih x (h.2 x p) (fun xs ok => pr (x::xs) (.pi p ok))⟩

theorem normal (h : fieldsOf r d a t) : SN r t := by
  cases a with
  | ordinary a => exact a.sn h
  | self => exact Data.sn h
  | pi => exact h.1

theorem reduce (h : fieldsOf r d a t) (s : Steps r t u) : fieldsOf r d a u := by
  induction a generalizing t u with
  | ordinary a => exact a.steps h s
  | self => exact Data.steps h s
  | pi _ _ ih =>
    exact ⟨sn_steps h.1 s,fun x p => ih x (h.2 x p) (stepsLeft s x)⟩

-- An accepted shape supplies the exact recursive and nonrecursive positions.
-- 'other' and the domains of 'pi' have no occurrences of the family.
inductive Describes : FieldTy → Field r → Prop where
  | other (c) : Describes (.other false) (.ordinary c)
  | self : Describes (.selfApp false) .self
  | pi (a) {p b} : (∀ x, Describes p (b x)) → Describes (.pi false p) (.pi a b)

theorem positive_shape {p} (h : Describes p a) : positive p := by
  induction h with
  | other | self => rfl
  | pi _ _ ih => exact ih (.var 0)

-- This model covers a family that occurs in its fields without a container.
def direct : FieldTy → Bool
  | .other _ | .selfApp _ => true
  | .pi _ p => direct p
  | .inst .. | .both .. => false

theorem shape_exists (r : Rules) {p} (ok : positive p) (plain : direct p) :
    ∃ a : Field r, Describes p a := by
  induction p with
  | other b =>
    cases b
    · exact ⟨_,.other (.top r)⟩
    · contradiction
  | selfApp b =>
    cases b
    · exact ⟨_,.self⟩
    · contradiction
  | pi b p ih =>
    cases b
    · obtain ⟨a,h⟩ := ih ok plain
      exact ⟨.pi (.top r) (fun _ => a),.pi _ (fun _ => h)⟩
    · contradiction
  | inst | both => contradiction

abbrev Many (r : Rules) (xs ys : Terms) := Parallel r (xs.map plain) (ys.map plain)

theorem many_len {xs ys} (p : Many r xs ys) : xs.length = ys.length := by
  have len {es ds} (q : Parallel r es ds) : es.length = ds.length := by
    induction q with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simpa using len p

theorem many_parts {ps xs ys} (p : Many r (ps ++ xs) ys) :
    ∃ qs zs, ys = qs ++ zs ∧ Many r ps qs ∧ Many r xs zs := by
  induction ps generalizing ys with
  | nil => exact ⟨[],_,rfl,.nil,p⟩
  | cons x ps ih =>
    cases ys with
    | nil => cases p
    | cons y ys =>
      cases p with
      | cons h t =>
        obtain ⟨qs,zs,rfl,l,m⟩ := ih t
        exact ⟨y::qs,zs,rfl,.cons h l,m⟩

theorem many_select {xs ys} {i : Nat} {y} (p : Many r xs ys) (h : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ Steps r x y := by
  have hlt : i < xs.length := (many_len p).symm ▸ selected_lt h
  have e := List.getElem?_eq_getElem hlt
  obtain ⟨z,u,s⟩ := p.atArg e
  rw [h] at u; cases u
  exact ⟨_,e,s⟩

structure Layout (r : Rules) where
  name : String
  params : Nat
  accepts : String → Terms → Terms → Prop
  field : String → Terms → Terms → Nat → Field r
  stable : ∀ {n ps qs fs gs}, accepts n ps fs → Many r ps qs → Many r fs gs →
    accepts n qs gs ∧ field n ps fs = field n qs gs

namespace Layout

def family (L : Layout r) : FamilySpec where
  name := L.name
  params := L.params
  allowed n ps fs := L.accepts n ps fs ∧ ∀ i x, fs[i]? = some x → base r (L.field n ps fs i) x
  project n ps fs i args := Arguments r (L.field n ps fs i) args

def Good (L : Layout r) (n : String) (ps fs : Terms) :=
  L.accepts n ps fs ∧ ∀ i x, fs[i]? = some x → fieldsOf r L.family.data (L.field n ps fs i) x

variable {L : Layout r} {n : String} {ps qs fs gs : Terms}

theorem Good.steps (h : L.Good n ps fs) (p : Many r ps qs) (q : Many r fs gs) :
    L.Good n qs gs := by
  obtain ⟨a,e⟩ := L.stable h.1 p q
  refine ⟨a,?_⟩
  intro i y hy
  obtain ⟨x,hx,s⟩ := many_select q hy
  rw [← e]
  exact reduce (h.2 i x hx) s

theorem construct (len : ps.length = L.params) (args : ∀ p ∈ ps, SN r p)
    (h : L.Good n ps fs) :
    Data r L.family.data (apps (ctor L.name n) (ps ++ fs)) := by
  apply Data.construct
  · intro t ht
    rcases List.mem_append.mp ht with a | b
    · exact args t a
    · obtain ⟨i,hi,e⟩ := List.getElem_of_mem b
      exact normal (h.2 i t (by rw [List.getElem?_eq_getElem hi,e]))
  intro ys p
  obtain ⟨qs,gs,rfl,hp,hg⟩ := many_parts p
  have ok := h.steps hp hg
  have qlen : qs.length = L.family.params := (many_len hp).symm.trans len
  constructor
  · exact ⟨_,qs,gs,rfl,qlen,ok.1,fun i x e => nonrecursive (ok.2 i x e)⟩
  · rintro t ⟨m,us,vs,i,x,args',e,ul,sel,pr,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := FamilySpec.constructor_unique e qlen ul
    exact projects (ok.2 i x sel) args' pr

theorem destruct (h : Data r L.family.data t) (len : ps.length = L.params)
    (s : Steps r t (apps (ctor L.name n) (ps ++ fs))) :
    L.Good n ps fs := by
  obtain ⟨⟨a,q⟩,children⟩ := FamilySpec.fields h s len
  exact ⟨a,fun i x e => rebuild (q i x e) (fun xs p => children i x xs e p)⟩

end Layout

namespace Layout
variable {L : Layout r} {bs : List Branch} {ps : Terms} {m s : Term}

theorem eliminate (C : Candidate r) (ok : Stable r)
    (ar : r.parameters L.name = some L.params)
    (data : Data r L.family.data s)
    (params : ∀ p ∈ ps, SN r p) (motive : SN r m)
    (branches : ∀ b ∈ bs, SN r b.2.2)
    (cover : ∀ n ps fs, L.accepts n ps fs →
      ∃ t, bs.find? (fun b : Branch => b.1 == n) = some (n,fs.length,t))
    (body : ∀ n ps fs b, Steps r s (apps (ctor L.name n) (ps ++ fs)) →
      ps.length = L.params → L.Good n ps fs →
      bs.find? (fun c : Branch => c.1 == n) = some (n,fs.length,b) →
      C.mem (subst (replace fs) b)) :
    C.mem (Kernel.casesOn L.name ps m s bs) := by
  apply Data.eliminate C ok data params motive branches
    (FamilySpec.coverage (F := L.family) ar (fun n qs fs p => cover n qs fs p.1))
  rintro v fs b h _ ⟨qs,n,rfl,len,e⟩
  have size := (Option.some.inj (len.symm.trans ar))
  exact body n qs fs b h size (destruct data size h) e

end Layout

end Tautic.Kernel.Positive
