import Tautic.KernelBlocks

namespace Tautic.Kernel
open Term

abbrev memberEdges (n : Nat) (ds : List Member) :=
  ds.flatMap fun (_,a,b) => [plain a,(n,b)]

inductive Change (r : Rules) : List Member → List Member → Prop where
  | ty {k a c b ds} : Step r a c → Change r ((k,a,b)::ds) ((k,c,b)::ds)
  | body {k a b c ds} : Step r b c → Change r ((k,a,b)::ds) ((k,a,c)::ds)
  | more {m ds es} : Change r ds es → Change r (m::ds) (m::es)

variable {r : Rules} {ds es : List Member} {i k : Nat} {a b h g : Term}

theorem change_of_edges {n vs} (p : EdgeRed r (memberEdges n ds) vs) :
    ∃ es, Change r ds es ∧ vs = memberEdges n es := by
  induction ds generalizing vs with
  | nil => cases p
  | cons x ds ih =>
    obtain ⟨k,a,b⟩ := x
    cases p with
    | head s => exact ⟨_,.ty s,rfl⟩
    | tail e =>
      cases e with
      | head s => exact ⟨_,.body s,rfl⟩
      | tail q =>
        obtain ⟨es,z,rfl⟩ := ih q
        exact ⟨_,.more z,rfl⟩

theorem Change.names (h : Change r ds es) : ds.map Prod.fst = es.map Prod.fst := by
  induction h with
  | ty | body => rfl
  | more _ ih => rw [List.map_cons,List.map_cons,ih]

theorem Change.len (h : Change r ds es) : ds.length = es.length := by
  simpa using congrArg List.length h.names

theorem Change.stepped (h : Change r ds es) (n : Nat) (tag : Head) (l : Edges) :
    Step r (node tag (l ++ memberEdges n ds)) (node tag (l ++ memberEdges n es)) := by
  induction h generalizing l with
  | ty s => exact .under tag l 0 _ s
  | @body k a b c ds s =>
    simpa [memberEdges, List.append_assoc] using
      Step.under tag (l ++ [plain a]) n (memberEdges n ds) s
  | @more m ds es _ ih =>
    obtain ⟨k,a,b⟩ := m
    simpa [memberEdges,List.append_assoc] using ih (l ++ [plain a,(n,b)])

theorem Change.group_step (h : Change r ds es) (i) : Step r (group ds i) (group es i) := by
  unfold group
  rw [h.names,h.len]
  exact h.stepped es.length _ []

theorem Change.selected (h : Change r ds es) (sel : ds[i]? = some (k,a,b)) :
    ∃ a' b', es[i]? = some (k,a',b') ∧ Steps r b b' := by
  induction h generalizing i with
  | ty s =>
    cases i with
    | zero => cases sel; exact ⟨_,_,rfl,.refl⟩
    | succ => exact ⟨_,_,sel,.refl⟩
  | body s =>
    cases i with
    | zero => cases sel; exact ⟨_,_,rfl,.tail .refl s⟩
    | succ => exact ⟨_,_,sel,.refl⟩
  | more _ ih =>
    cases i with
    | zero => exact ⟨_,_,sel,.refl⟩
    | succ => exact ih sel

theorem Change.subs (h : Change r ds es) (j) :
    Steps r (replace (selves ds) j) (replace (selves es) j) := by
  unfold replace selves
  rw [h.len,List.length_map,List.length_map,← List.map_reverse,← List.map_reverse,
    List.getElem?_map,List.getElem?_map]
  cases (List.range es.length).reverse[j]? with
  | none => exact .refl
  | some i => exact .tail .refl (h.group_step i)

theorem Block.step (ok : Stable r) (p : Block h k b) (s : Step r h g) :
    ∃ u, Block g k u ∧ Steps r b u := by
  cases p with
  | single k a t =>
    rcases s.nodeInv with root | ⟨vs,rfl,edge⟩
    · have red : Root r (apps (fix k a t) []) g := root
      obtain ⟨_,x,hx,_⟩ := (Block.single k a t).root_inv red
      simp at hx
    · cases edge with
      | head e =>
        exact ⟨_,.single _ _ _,steps_inst ok t (.tail .refl s)⟩
      | tail q =>
        cases q with
        | head e =>
          exact ⟨_,.single _ _ _,(steps_inst ok t (.tail .refl s)).tail (e.sub ok _)⟩
        | tail u => cases u
  | @many ds i k a t sel =>
    rcases s.nodeInv with root | ⟨vs,rfl,edge⟩
    · have red : Root r (apps (group ds i) []) g := root
      obtain ⟨_,x,hx,_⟩ := (Block.many sel).root_inv red
      simp at hx
    · obtain ⟨es,changed,rfl⟩ := change_of_edges edge
      obtain ⟨_,u,sel',q⟩ := changed.selected sel
      rw [changed.names,changed.len]
      exact ⟨_,.many sel',(sub_steps ok t changed.subs).trans (q.sub ok _)⟩

theorem Root.not_bare_rec {tag : Head} {cs : Edges} {u}
    (isRec : (∃ k, tag = .fix k) ∨ ∃ ns i, tag = .group ns i)
    (p : Root r (node tag cs) u) : False := by
  generalize eq : node tag cs = y at p
  cases p with
  | @fixR k a b xs x sel _ =>
    have ne : xs ≠ [] := by intro e; subst xs; simp at sel
    clear sel
    induction xs using snoc with
    | nil => contradiction
    | last xs z _ =>
      rw [apps_snoc] at eq
      rcases isRec with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> cases eq
  | @groupR ds i k a b xs x _ sel _ =>
    have ne : xs ≠ [] := by intro e; subst xs; simp at sel
    clear sel
    induction xs using snoc with
    | nil => contradiction
    | last xs z _ =>
      rw [apps_snoc] at eq
      rcases isRec with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> cases eq
  | _ => rcases isRec with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> cases eq

theorem fix_sn (k) (ty : SN r a) (body : SN r b) : SN r (fix k a b) := by
  apply sn_node
  · simp [plain,bindOne,ty,body]
  · exact fun _ red => False.elim (red.not_bare_rec (.inl ⟨_,rfl⟩))

theorem group_sn (i) (args : ∀ y ∈ ds, SN r y.2.1 ∧ SN r y.2.2) :
    SN r (group ds i) := by
  apply sn_node
  · intro e he
    obtain ⟨⟨k,a,b⟩,hd,hh⟩ := List.mem_flatMap.mp he
    rcases List.mem_cons.mp hh with rfl | hh
    · exact (args _ hd).1
    · obtain rfl := List.mem_singleton.mp hh
      exact (args _ hd).2
  · exact fun _ red => False.elim (red.not_bare_rec (.inr ⟨_,_,rfl⟩))

theorem Steps.apps_of (s : Steps r a b) (xs) : Steps r (apps a xs) (apps b xs) := by
  induction xs generalizing a b with
  | nil => exact s
  | cons x xs ih => exact ih (stepsLeft s x)

theorem Parallel.args {xs ys : Terms} (p : Parallel r (xs.map plain) (ys.map plain))
    (h : Term) : Steps r (apps h xs) (apps h ys) := by
  induction xs generalizing ys h with
  | nil =>
    cases ys with
    | nil => exact .refl
    | cons => cases p
  | cons x xs ih =>
    cases ys with
    | nil => cases p
    | cons y ys =>
      cases p with
      | cons s q => exact ((stepsRight h s).apps_of xs).trans (ih q (app h y))

theorem Parallel.atArg {xs ys : Terms} {x} (p : Parallel r (xs.map plain) (ys.map plain))
    (sel : xs[k]? = some x) : ∃ y, ys[k]? = some y ∧ Steps r x y := by
  induction xs generalizing ys k with
  | nil => simp at sel
  | cons z xs ih =>
    cases ys with
    | nil => cases p
    | cons y ys =>
      cases p with
      | cons s q =>
        cases k with
        | zero => cases sel; exact ⟨_,rfl,s⟩
        | succ j => exact ih (ys := ys) (k := j) q sel

end Tautic.Kernel
