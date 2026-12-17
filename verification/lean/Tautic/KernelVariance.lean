import Tautic.KernelTelescope

namespace Tautic.Dependent.Link.Inductive
open Sem Quasi
open Kernel (Rules Candidate Term SN Stable inScope)

variable {r : Rules} {Γ : Ctx} {W : World} {σ : Kernel.Sub}
  {a b t f x : Tm} {v u d : Obj} {i j : SortK} {n k id : Nat}

variable {A B : Candidate r} {T : Table} {M : Interpretation r}

-- In a function domain an arbitrary argument of a well-formed type
-- can always be forgotten to SN. In a result this would be unsound.
def Within (r : Rules) (W : World) (a : Tm) (A : Candidate r) :=
  ∃ d, TypeOf r W a d ∧ ∀ y u, Good r (meaning W a) y u →
    ∀ t, (decode r (meaning W a) d y u).mem t → A.mem t

def Realizes (r : Rules) (W : World) (a : Tm) (A : Candidate r) :=
  ∃ d, TypeOf r W a d ∧ ∀ y u, Good r (meaning W a) y u →
    ∀ t, A.mem t → (decode r (meaning W a) d y u).mem t

theorem within_of_constant (h : Constant r W a A) : Within r W a A := by
  obtain ⟨d,e,k⟩ := h
  exact ⟨d,e,fun y u g => by rw [k _ _ g]; exact fun _ p => p⟩

theorem realizes_of_constant (h : Constant r W a A) : Realizes r W a A := by
  obtain ⟨d,e,k⟩ := h
  exact ⟨d,e,fun y u g => by rw [k _ _ g]; exact fun _ p => p⟩

theorem erased_domain (g : Formed Γ a) (p : Ready r Γ W) :
    Within r W a (Candidate.top r) := by
  obtain ⟨_,h⟩ := g
  obtain ⟨d,e⟩ := evaluate h p
  exact ⟨d,⟨_,e⟩,fun _ _ _ _ v => Candidate.sn _ v⟩

theorem realize_arrow (p : Ready r Γ W) (fb : Formed (a::Γ) b)
    (h : Within r W a A)
    (q : ∀ x u, Good r (meaning W a) x u →
      Realizes r (shift W (meaning W a) x u) b B) :
    Realizes r W (.pi a b) (Kernel.Model.arrow A B) := by
  obtain ⟨d,⟨i,e⟩,l⟩ := h
  obtain ⟨j,c⟩ := fb
  obtain ⟨g,k⟩ := select_all (a := a) (b := b) (j := j) p (evaluate c)
  refine ⟨_,⟨_,eval_pi e k⟩,?_⟩
  intro y u hy f m
  change (decode r (pi (meaning W a) (family W b)) _ _ _).mem f
  rw [decode_pi hy (k.is p) (e.good p).ok]
  refine ⟨Candidate.sn _ m,?_⟩
  intro z x hx
  have hc := k.is p
  have good := call_good (r := r) (v := u) (w := z.val)
    (hy.ok.apply z.good.ok (e.good p).ok hc)
    z.good.ok (isPi (e.good p).ok hc) hc
  obtain ⟨w,v,hv⟩ := q _ _ z.good
  rw [TypeOf.unique (p.up z.good) v ⟨_,k _ _ z.good⟩,meaning_open] at hv
  exact hv _ _ good _ (m x (l _ _ z.good x hx))

structure InputType (T : Table) (Γ : Ctx) (t : Tm) where
  sig : Signature
  formed : Valid Γ → Formed Γ t
  upper : ∀ {r W} {M : Interpretation r}, Valid Γ → Ready r Γ W → Tracks r M T W →
    Within r W t (sig.denote M)

structure OutputType (T : Table) (Γ : Ctx) (t : Tm) where
  sig : Signature
  formed : Valid Γ → Formed Γ t
  lower : ∀ {r W} {M : Interpretation r}, Valid Γ → Ready r Γ W → Tracks r M T W →
    Realizes r W t (sig.denote M)

def input (n : Nat) (T : Table) (Γ : Ctx) (a : Tm) : Option (InputType T Γ a) := do
  if let some p := interpret n T Γ a then
    return ⟨p.sig,p.formed,fun g w l => within_of_constant (p.uniform g w l)⟩
  match a with
  | .var i =>
    let k ← Cumulative.kind (Cumulative.infer n) Γ (.var i)
    return ⟨.erased,fun g => ⟨_,k.property g⟩,fun g w _ => erased_domain ⟨_,k.property g⟩ w⟩
  | _ => none

def output : Nat → (T : Table) → (Γ : Ctx) → (t : Tm) → Option (OutputType T Γ t)
  | 0, _, _, _ => none
  | n+1, T, Γ, .pi a b => do
    let p ← input n T Γ a
    let q ← output n (none :: T) (a :: Γ) b
    return ⟨.arrow p.sig q.sig,by
      intro g
      obtain ⟨_,d⟩ := p.formed g
      obtain ⟨_,e⟩ := q.formed (g.extend (p.formed g))
      exact ⟨_,.pi d e⟩,by
      intro r W M g w l
      have u : Valid (a::Γ) := g.extend (p.formed g)
      exact realize_arrow w (q.formed u) (p.upper g w l)
        (fun _ _ h => q.lower u (w.up h) (l.up _ _ _))⟩
  | n+1, T, Γ, t => do
    let p ← interpret (n+1) T Γ t
    return ⟨p.sig,p.formed,fun g w l => realizes_of_constant (p.uniform g w l)⟩

variable {C L : Context} {z y : Term} {s : Signature}
open Source

def provide (n : Nat) (C : Context) (z ty : Term) (s : Signature) : Option Context := do
  let a ← capture C.types C.values n ty
  let p ← output n C.table C.types a.term
  if Kernel.scopedAt 0 z && !(z == bot) && p.sig == s then
    some (extend C a.term z none)
  else none

theorem provided (ok : Stable r) (h : ValidCtx r M C)
    (m : (s.denote M).mem z) (p : provide n C z y s = some L) :
    ValidCtx r M L ∧ SN r z ∧ SN r y := by
  unfold provide at p
  obtain ⟨a,_,q⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨cell,_,k⟩ := Option.bind_eq_some_iff.mp q
  split at k
  · rename_i chk
    cases k
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at chk
    obtain ⟨⟨cl,ne⟩,rfl⟩ := chk
    obtain ⟨E,tr,anchor⟩ := h
    have form := cell.formed E.valid
    obtain ⟨d,⟨i,e⟩,l⟩ := cell.lower E.valid E.ready tr
    obtain ⟨⟨x,v,g⟩⟩ := freshArg E.ready e
    let F := E.add form ⟨i,e⟩ g (l x v g z m) ((Kernel.scopedAt_iff _ _).mp cl)
    have t : Tracks r M (none::C.table) F.W := tr.up _ _ _
    obtain ⟨_,u⟩ := form
    exact ⟨shifted (E := E) (x := x) (v := v) t rfl ne anchor,Candidate.sn _ m,
      Kernel.sn_steps (Version.computes ok u a.version E.ready E.fit).normal (a.linked r)⟩
  · contradiction

end Tautic.Dependent.Link.Inductive
