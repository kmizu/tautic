import Tautic.Logic

/- Termination of call-by-value execution on closed propositional proofs.
   The proof constructs a finite evaluation derivation without a fuel bound.
   This is weaker than strong normalization under arbitrary reduction. -/
namespace Tautic.Logic

inductive Value where
  | clos (env : List Value) (body : Proof)
  | pair (l r : Value)
  | left (v : Value)
  | right (v : Value)

abbrev Env := List Value

inductive Eval : Env → Proof → Value → Prop where
  | var {e i v} : e[i]? = some v → Eval e (.var i) v
  | lam {e a b} : Eval e (.lam a b) (.clos e b)
  | app {e f x captured b arg v} :
      Eval e f (.clos captured b) → Eval e x arg → Eval (arg :: captured) b v → Eval e (.app f x) v
  | letE {e a t b v w} : Eval e t v → Eval (v :: e) b w → Eval e (.letE a t b) w
  | pair {e p q v w} : Eval e p v → Eval e q w → Eval e (.pair p q) (.pair v w)
  | left {e p b v} : Eval e p v → Eval e (.left p b) (.left v)
  | right {e a p v} : Eval e p v → Eval e (.right a p) (.right v)
  | split {e p body v w u} :
      Eval e p (.pair v w) → Eval (w :: v :: e) body u → Eval e (.split p body) u
  | casesL {e p l r v w} : Eval e p (.left v) → Eval (v :: e) l w → Eval e (.cases p l r) w
  | casesR {e p l r v w} : Eval e p (.right v) → Eval (v :: e) r w → Eval e (.cases p l r) w

def realizes : Formula → Value → Prop
  | .bot, _ | .atom _, _ => False
  | .arr a b, .clos e p =>
      ∀ v, realizes a v → ∃ w, Eval (v :: e) p w ∧ realizes b w
  | .conj a b, .pair v w => realizes a v ∧ realizes b w
  | .disj a _, .left v => realizes a v
  | .disj _ b, .right w => realizes b w
  | _, _ => False

def envOK (Γ : Ctx) (e : Env) :=
  ∀ (i : Nat) a, Γ[i]? = some a → ∃ v, e[i]? = some v ∧ realizes a v

theorem envPush {Γ e a v} (he : envOK Γ e) (hv : realizes a v) :
    envOK (a :: Γ) (v :: e) := by
  intro i b h
  cases i with
  | zero =>
    simp at h
    subst b
    exact ⟨v, rfl, hv⟩
  | succ i => exact he i b h

theorem fundamental {Γ p t e} (typed : infer Γ p = some t) (ctx : envOK Γ e) :
    ∃ v, Eval e p v ∧ realizes t v := by
  induction p generalizing Γ e t with
  | var i =>
    obtain ⟨v,h,r⟩ := ctx i _ typed
    exact ⟨v,.var h,r⟩
  | lam a b ih =>
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp typed
    refine ⟨_,.lam, ?_⟩
    simp only [realizes]
    exact fun _ hv => ih ht (envPush ctx hv)
  | app f x ihf ihx =>
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at typed
    obtain ⟨a,hf,h⟩ := typed
    cases a with
    | arr a b =>
      by_cases hx : infer Γ x = some a
      · simp [hx, guard] at h
        subst t
        obtain ⟨v,ev,rv⟩ := ihf hf ctx
        obtain ⟨arg,ea,ra⟩ := ihx hx ctx
        cases v <;> simp only [realizes] at rv
        ·
          obtain ⟨w,ew,rw⟩ := rv arg ra
          exact ⟨w,.app ev ea ew,rw⟩
        all_goals contradiction
      · simp [hx, guard] at h; contradiction
    | _ => contradiction
  | letE a v b iv ib =>
    simp [infer] at typed
    obtain ⟨u,eu,ru⟩ := iv typed.1 ctx
    obtain ⟨w,ew,rw⟩ := ib typed.2 (envPush ctx ru)
    exact ⟨w,.letE eu ew,rw⟩
  | pair p q ip iq =>
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at typed
    obtain ⟨a,hp,b,hq,h⟩ := typed
    cases h
    obtain ⟨v,ev,rv⟩ := ip hp ctx
    obtain ⟨w,ew,rw⟩ := iq hq ctx
    exact ⟨_,.pair ev ew, by simp [realizes, rv, rw]⟩
  | left p b ih =>
    obtain ⟨_,hp,rfl⟩ := Option.map_eq_some_iff.mp typed
    obtain ⟨v,ev,rv⟩ := ih hp ctx
    exact ⟨_,.left ev, by simpa [realizes] using rv⟩
  | right a p ih =>
    obtain ⟨_,hp,rfl⟩ := Option.map_eq_some_iff.mp typed
    obtain ⟨v,ev,rv⟩ := ih hp ctx
    exact ⟨_,.right ev, by simpa [realizes] using rv⟩
  | split p b ip ib =>
    simp only [infer] at typed
    split at typed
    · rename_i a b hp
      obtain ⟨v,ev,rv⟩ := ip hp ctx
      cases v <;> simp only [realizes] at rv
      case pair =>
        obtain ⟨w,ew,rw⟩ := ib typed (envPush (envPush ctx rv.1) rv.2)
        exact ⟨w,.split ev ew,rw⟩
      all_goals contradiction
    · contradiction
  | cases p l r ip il ir =>
    simp only [infer] at typed
    split at typed
    · rename_i a b hp
      split at typed
      · rename_i same
        obtain ⟨v,ev,rv⟩ := ip hp ctx
        cases v <;> simp only [realizes] at rv
        case left =>
          obtain ⟨w,ew,rw⟩ := il typed (envPush ctx rv)
          exact ⟨w,.casesL ev ew,rw⟩
        case right =>
          obtain ⟨w,ew,rw⟩ := ir (same.symm.trans typed) (envPush ctx rv)
          exact ⟨w,.casesR ev ew,rw⟩
        all_goals contradiction
      · contradiction
    · contradiction
  | absurd p t ih =>
    simp [infer] at typed
    obtain ⟨v,_,rv⟩ := ih typed.1 ctx
    simp [realizes] at rv

theorem closed_terminates {p t} (typed : infer [] p = some t) :
    ∃ v, Eval [] p v ∧ realizes t v :=
  fundamental typed (by simp [envOK])

theorem disjunction_property {p a b} (h : infer [] p = some (.disj a b)) :
    (∃ v, Eval [] p (.left v) ∧ realizes a v) ∨
    (∃ v, Eval [] p (.right v) ∧ realizes b v) := by
  obtain ⟨v,ev,rv⟩ := closed_terminates h
  cases v <;> simp only [realizes] at rv
  case left => exact .inl ⟨_,ev,rv⟩
  case right => exact .inr ⟨_,ev,rv⟩
  all_goals contradiction

end Tautic.Logic
