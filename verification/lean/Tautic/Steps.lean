import Tautic.Closure
import Tautic.Fuel

namespace Tautic.Dependent.NbE.Closure
open Tm

-- The cost counts Scala calls, not Lean recursion depth. The two additional
-- visits in an application are evaluate(App) and applyValue.
inductive Steps : List Runtime → Tm → Runtime → Nat → Prop where
  | sortK {c s} : Steps c (sort s) (.universe s) 1
  | varK {c i v} : c[i]? = some v → Steps c (var i) v 1
  | lamK {c a b v k} : Steps c a v k → Steps c (lam a b) (.lam v b c) (k+1)
  | piK {c a b v k} : Steps c a v k → Steps c (pi a b) (.pi v b c) (k+1)
  | betaK {c f x a b e u w i j k} :
      Steps c f (.lam a b e) i → Steps c x u j → Steps (u::e) b w k →
      Steps c (app f x) w (i+j+k+2)
  | neutralK {c f x v u i j} :
      Steps c f v i → Steps c x u j →
      (match v with | .level _ | .app .. => True | _ => False) →
      Steps c (app f x) (.app v u) (i+j+2)

theorem has_steps {n c t v} (h : scala n c t = some v) : ∃ k, Steps c t v k := by
  induction n generalizing c t v with
  | zero => contradiction
  | succ n ih =>
    cases t with
    | sort => simp [scala] at h; subst v; exact ⟨_,.sortK⟩
    | var => exact ⟨_,.varK h⟩
    | lam a b | pi a b =>
      rw [scala] at h
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨k, hk⟩ := ih hx
      first | exact ⟨_,.lamK hk⟩ | exact ⟨_,.piK hk⟩
    | app f x =>
      simp [scala, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, u, hu, h⟩ := h
      obtain ⟨i,hi⟩ := ih ha
      obtain ⟨j,hj⟩ := ih hu
      cases a <;> simp at h
      · subst v; exact ⟨_,.neutralK hi hj trivial⟩
      · subst v; exact ⟨_,.neutralK hi hj trivial⟩
      · obtain ⟨k,hk⟩ := ih h; exact ⟨_,.betaK hi hj hk⟩

theorem Steps.enough {c t v k} (p : Steps c t v k) (n : Nat) (h : k ≤ n) :
    scala n c t = some v := by
  induction p generalizing n with
  | sortK => cases n with | zero => omega | succ => rfl
  | varK e => cases n with | zero => omega | succ => exact e
  | lamK _ ih | piK _ ih =>
    cases n with
    | zero => omega
    | succ n => simp [scala, ih n (by omega)]
  | betaK _ _ _ i j k =>
    cases n with
    | zero => omega
    | succ n => simp [scala, i n (by omega), j n (by omega), k n (by omega)]
  | @neutralK _ _ _ v _ _ _ _ _ hv i j =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scala, i n (by omega), j n (by omega)]
      cases v <;> first | rfl | contradiction

open Tautic.Control Tautic.Control.Recursive

def code : Tm → Expr
  | .sort .prop => .atom 0
  | .sort (.type i) => .atom (i+1)
  | .var i => .var i
  | .lam a b => .binder false (code a) (code b)
  | .pi a b => .binder true (code a) (code b)
  | .app f x => .app (code f) (code x)

def append (v x : Value) : Value :=
  match v with
  | .level i es => .level i (es ++ [.app x])
  | _ => v

mutual
  def encode : Runtime → Value
    | .universe .prop => .atom 0
    | .universe (.type i) => .atom (i+1)
    | .level i => .level i []
    | .lam a b c => .binder false (encode a) (code b) (encodeEnv c)
    | .pi a b c => .binder true (encode a) (code b) (encodeEnv c)
    | .app f x => append (encode f) (encode x)
  def encodeEnv : List Runtime → List Value
    | [] => []
    | x::xs => encode x :: encodeEnv xs
end

theorem env_map (c : List Runtime) : encodeEnv c = c.map encode := by
  induction c <;> simp [encodeEnv, *]

inductive Well : Runtime → Prop where
  | universe (s) : Well (.universe s)
  | level (l) : Well (.level l)
  | lam {a b c} : Well a → (∀ v ∈ c, Well v) → Well (.lam a b c)
  | pi {a b c} : Well a → (∀ v ∈ c, Well v) → Well (.pi a b c)
  | app {f x} : Well f → Well x → (∃ l es, encode f = .level l es) → Well (.app f x)

theorem well_neutral {f : Runtime}
    (e : match f with | .level _ | .app .. => True | _ => False) (h : Well f) :
    ∃ l es, encode f = .level l es := by
  cases h with
  | level => exact ⟨_,_,rfl⟩
  | app _ _ k => obtain ⟨l,es,hl⟩ := k; simp [encode, hl, append]
  | _ => contradiction

theorem Steps.well {c t v k} (p : Steps c t v k) (h : ∀ u ∈ c, Well u) : Well v := by
  induction p with
  | sortK => constructor
  | varK eq => exact h _ (List.mem_of_getElem? eq)
  | lamK _ i => exact .lam (i h) h
  | piK _ i => exact .pi (i h) h
  | betaK _ _ _ i j l =>
    cases i h with
    | lam _ he =>
      apply l
      intro w hw
      rcases List.mem_cons.mp hw with rfl | m
      · exact j h
      · exact he w m
  | neutralK _ _ e i j => exact .app (i h) (j h) (well_neutral e (i h))

abbrev machine (d : Nat) := iterate dispatch generated d

theorem bind_ok {α β : Type} {s t : Nat} {a : α} {f : Step α} (g : α → Step β)
    (h : f.run s = some (.ok a, t)) : (f >>= g).run s = (g a).run t := by
  change (f >>= g).run.run s = _
  change f.run.run s = _ at h
  rw [ExceptT.run_bind, StateT.run_bind, h]
  rfl

theorem tick_ok (s : Nat) (h : 1 < s) : tick.run s = some (.ok (), s-1) := by
  cases s with
  | zero => omega
  | succ s => cases s with | zero => omega | succ => rfl

theorem eval_tick (d s : Nat) (c t) :
    (machine (d+1)).eval c t s = (evalStep (machine d) c t).run s := rfl

theorem call_ok {s t : Nat} {v : Value} {f : Run Value Failure Nat}
    (h : f s = some (.ok v,t)) : (invoke f).run s = some (.ok v,t) := h

theorem Steps.executed {c t v k} (p : Steps c t v k) (ok : ∀ u ∈ c, Well u)
    (d s : Nat) (hd : k ≤ d) (hs : k < s) :
    (machine d).eval (encodeEnv c) (code t) s = some (.ok (encode v), s-k) := by
  induction p generalizing d s with
  | sortK =>
    rename_i c i
    cases d with
    | zero => omega
    | succ d =>
      cases s with
      | zero => omega
      | succ s => cases s with | zero => omega | succ => cases i <;> rfl
  | @varK c i v eq =>
    cases d with
    | zero => omega
    | succ d =>
      have lookup : (encodeEnv c)[i]? = some (encode v) := by
        rw [env_map, List.getElem?_map, eq]; rfl
      rw [eval_tick, code, evalStep, bind_ok _ (tick_ok s hs)]
      simp only [lookup]; rfl
  | @lamK c a b v k _ ih | @piK c a b v k _ ih =>
    cases d with
    | zero => omega
    | succ d =>
      have q := ih ok d (s-1) (by omega) (by omega)
      rw [eval_tick, code, evalStep, bind_ok _ (tick_ok s (by omega))]
      simp only
      rw [bind_ok _ (call_ok q), show s-1-k = s-(k+1) by omega]
      rfl
  | @betaK c f x a b e u w i j k pf px _ ih jh kh =>
    obtain ⟨d, rfl⟩ : ∃ m, d = m+2 := ⟨d-2, by omega⟩
    have h₁ := ih ok (d+1) (s-1) (by omega) (by omega)
    have h₂ := jh ok (d+1) (s-1-i) (by omega) (by omega)
    rw [eval_tick, code, evalStep, bind_ok _ (tick_ok s (by omega))]
    simp only
    rw [bind_ok _ (call_ok h₁), bind_ok _ (call_ok h₂)]
    change (applyStep (generated (machine d)) (encode (.lam a b e)) (encode u)).run (s-1-i-j) = _
    rw [encode, applyStep, bind_ok _ (tick_ok _ (by omega))]
    have hw : ∀ z ∈ u::e, Well z := by
      cases pf.well ok with
      | lam _ he =>
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact px.well ok
        · exact he _ h
    have hk := kh hw d (s-1-i-j-1) (by omega) (by omega)
    rw [show s-(i+j+k+2) = s-1-i-j-1-k by omega]
    exact hk
  | @neutralK c f x v u i j pf px e ih jh =>
    obtain ⟨d, rfl⟩ : ∃ m, d = m+2 := ⟨d-2, by omega⟩
    have h₁ := ih ok (d+1) (s-1) (by omega) (by omega)
    have h₂ := jh ok (d+1) (s-1-i) (by omega) (by omega)
    rw [eval_tick, code, evalStep, bind_ok _ (tick_ok s (by omega))]
    simp only
    rw [bind_ok _ (call_ok h₁), bind_ok _ (call_ok h₂)]
    change (applyStep (generated (machine d)) (encode v) (encode u)).run (s-1-i-j) = _
    obtain ⟨l,es,he⟩ := well_neutral e (pf.well ok)
    rw [encode, he, applyStep, bind_ok _ (tick_ok _ (by omega))]
    rw [show s-(i+j+2) = s-1-i-j-1 by omega]
    rfl

theorem bind_inv {α β : Type} {s t : Nat} {b : β} {f : Step α} {g : α → Step β}
    (h : (f >>= g).run s = some (.ok b,t)) :
    ∃ a u, f.run s = some (.ok a,u) ∧ (g a).run u = some (.ok b,t) := by
  change (f >>= g).run.run s = _ at h
  rw [ExceptT.run_bind, StateT.run_bind] at h
  cases e : f.run.run s with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    rcases p with ⟨a,u⟩
    cases a with
    | error => cases h
    | ok x => exact ⟨x,u,e,h⟩

theorem untick {α : Type} {s t : Nat} {a : α} {g : Unit → Step α}
    (h : (tick >>= g).run s = some (.ok a,t)) :
    1 < s ∧ (g ()).run (s-1) = some (.ok a,t) := by
  cases s with
  | zero => cases h
  | succ s =>
    cases s with
    | zero => cases h
    | succ s => exact ⟨by omega,h⟩

theorem pure_inv {α : Type} {s t : Nat} {a b : α}
    (h : (pure a : Step α).run s = some (.ok b,t)) : a = b ∧ s = t := by
  change some (Except.ok a, s) = (some (Except.ok b,t) : Answer _ Failure _) at h
  simpa using h

theorem Steps.related {k c a v l e} (p : Steps c a v k)
    (env : Related l c e) (scope : inScope c.length a) : ∃ y, Rel l v y := by
  have r := Closure.evaluation env k a scope
  rw [p.enough k (by omega)] at r
  cases he : eval k e a <;> rw [he] at r
  · cases r
  cases r with | ok rel => exact ⟨_,rel⟩

theorem reflects {d s t c a v l e} (h : (machine d).eval (encodeEnv c) (code a) s = some (.ok v,t))
    (ok : ∀ x ∈ c, Well x) :
    Related l c e → inScope c.length a → ∃ x k, Steps c a x k ∧ v = encode x ∧ s = t+k ∧ 0 < t := by
  induction d using Nat.strongRecOn generalizing c a v s t e with
  | ind d ih =>
    cases d with
    | zero => cases h
    | succ d =>
      intro env scope
      rw [eval_tick, evalStep] at h
      obtain ⟨hs,h⟩ := untick h
      cases a with
      | sort i =>
        cases i <;> simp only [code] at h <;> obtain ⟨rfl,rfl⟩ := pure_inv h <;>
          exact ⟨_,1,.sortK,rfl,by omega,by omega⟩
      | var i =>
        simp only [code, env_map, List.getElem?_map] at h
        cases e : c[i]? <;> rw [e] at h
        · rw [List.getElem?_eq_getElem (show i < c.length from scope)] at e; contradiction
        · obtain ⟨rfl,rfl⟩ := pure_inv h
          exact ⟨_,1,.varK e,rfl,by omega,by omega⟩
      | lam a b | pi a b =>
        simp only [code] at h
        obtain ⟨_,u,e,h⟩ := bind_inv h
        obtain ⟨x,k,p,rfl,eq,pos⟩ := ih d (by omega) e ok env (And.left scope)
        obtain ⟨rfl,rfl⟩ := pure_inv h
        first
        | exact ⟨_,_,.lamK p,rfl,by omega,pos⟩
        | exact ⟨_,_,.piK p,rfl,by omega,pos⟩
      | app f x =>
        simp only [code] at h
        obtain ⟨_,u,e,h⟩ := bind_inv h
        obtain ⟨_,w,g,h⟩ := bind_inv h
        obtain ⟨y,i,p,rfl,eq,_⟩ := ih d (by omega) e ok env (And.left scope)
        obtain ⟨z,j,q,rfl,eq',_⟩ := ih d (by omega) g ok env (And.right scope)
        cases d with
        | zero => cases h
        | succ d =>
          change (applyStep (generated (machine d)) (encode y) (encode z)).run w = _ at h
          unfold applyStep at h
          obtain ⟨hw,h⟩ := untick h
          cases y with
          | «universe» s => cases s <;> cases h
          | pi => cases h
          | lam a b captured =>
            have wk : ∀ r ∈ z::captured, Well r := by
              cases p.well ok with
              | lam _ he =>
                intro r hr
                rcases List.mem_cons.mp hr with rfl | m
                · exact q.well ok
                · exact he _ m
            obtain ⟨_,hy⟩ := p.related env (And.left scope)
            obtain ⟨_,hz⟩ := q.related env (And.right scope)
            cases hy with
            | lam _ hb capturedEnv =>
              obtain ⟨r,k,pb,hv,et,pos⟩ := ih d (by omega) (c := z::captured) (s := w-1) (t := t) (a := b) (v := v) h wk (Related.cons capturedEnv hz) hb
              exact ⟨_,_,.betaK p q pb,hv,by omega,pos⟩
          | level | app =>
            obtain ⟨l,es,he⟩ := well_neutral (by trivial) (p.well ok)
            rw [he] at h
            obtain ⟨rfl,rfl⟩ := pure_inv h
            exact ⟨_,_,.neutralK p q trivial,by rw [encode, he]; rfl,by omega,by omega⟩

def completes (c : List Runtime) (t : Tm) (v : Value) : Prop :=
  ∃ fuel left, (machine (fuel+1)).eval (encodeEnv c) (code t) fuel = some (.ok v,left)

theorem machine_iff {c t v l e} (env : Related l c e) (scope : inScope c.length t) (ok : ∀ x ∈ c, Well x) :
    completes c t v ↔ ∃ n x, scala n c t = some x ∧ v = encode x := by
  constructor
  · rintro ⟨s,t,h⟩
    obtain ⟨x,k,p,rfl,_,_⟩ := reflects h ok env scope
    exact ⟨k,x,p.enough k (by omega),rfl⟩
  · rintro ⟨n,x,h,rfl⟩
    obtain ⟨k,p⟩ := has_steps h
    exact ⟨k+1,_,p.executed ok _ _ (by omega) (by omega)⟩

theorem opened_well {c : List Runtime} (ok : ∀ x ∈ c, Well x) (d k : Nat) :
    ∀ x ∈ opened c d k, Well x := by
  induction k with
  | zero => exact ok
  | succ k ih =>
    have eq : opened c d (k+1) = .level (d+k) :: opened c d k := by
      simp [opened, List.range_succ]
    rw [eq]
    intro x h
    rcases List.mem_cons.mp h with rfl | m
    · exact .level _
    · exact ih x m

def uncode : Expr → Tm
  | .atom 0 => .sort .prop
  | .atom (i+1) => .sort (.type i)
  | .var i => .var i
  | .binder false a b => .lam (uncode a) (uncode b)
  | .binder true a b => .pi (uncode a) (uncode b)
  | .app a b => .app (uncode a) (uncode b)
  | _ => .var 0

theorem code_inj : Function.Injective code := by
  have h : Function.LeftInverse uncode code := by
    intro x
    induction x with
    | sort s => cases s <;> rfl
    | _ => simp [code, uncode, *]
  exact h.injective

theorem env_inj {c e} (ih : ∀ x ∈ c, ∀ y, Well y → encode x = encode y → x = y)
    (ok : ∀ x ∈ e, Well x) (eq : encodeEnv c = encodeEnv e) : c = e := by
  rw [env_map, env_map] at eq
  induction c generalizing e with
  | nil => simpa using eq
  | cons x xs hi =>
    cases e with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [ih x (by simp) y (ok y (by simp)) eq.1, hi (fun a m => ih a (by simp [m])) (fun a m => ok a (by simp [m])) eq.2]

theorem Well.injective {x} (hx : Well x) : ∀ y, Well y → encode x = encode y → x = y := by
  induction hx with
  | «universe» s =>
    intro y h eq
    cases h with
    | «universe» t => cases s <;> cases t <;> simp_all [encode]
    | app _ _ h => obtain ⟨_,_,he⟩ := h; cases s <;> simp [encode, he, append] at eq
    | _ => cases s <;> contradiction
  | level l =>
    intro y h eq
    cases h with
    | «universe» s => cases s <;> contradiction
    | app _ _ h => obtain ⟨_,_,he⟩ := h; simp [encode, he, append] at eq
    | _ => simp_all [encode] <;> omega
  | lam _ _ ia ic | pi _ _ ia ic =>
    intro y h eq
    cases h with
    | «universe» s => cases s <;> contradiction
    | app _ _ h => obtain ⟨_,_,he⟩ := h; simp [encode, he, append] at eq
    | _ =>
      simp [encode] at eq
      all_goals
        rename_i ha hc
        rw [ia _ ha eq.1, code_inj eq.2.1, env_inj ic hc eq.2.2]
  | app _ _ h i j =>
    obtain ⟨l,es,he⟩ := h
    intro y hy eq
    cases hy with
    | «universe» s => cases s <;> simp [encode, he, append] at eq
    | app f x h =>
      obtain ⟨k,fs,hf⟩ := h
      simp [encode, he, hf, append] at eq
      have rev := congrArg List.reverse eq.2
      simp at rev
      rw [i _ f (by rw [he,hf,eq.1,rev.2]), j _ x rev.1]
    | _ => simp [encode, he, append] at eq

-- Equality of all observable readbacks, existentially abstracting the two
-- different budget units. Both directions cover arbitrary captured values.
theorem opening_iff {d c e} (env : Related d c e) (ok : ∀ x ∈ c, Well x)
    (k : Nat) (t : Tm) (ht : inScope (c.length+k) t) (m : Nat) (out : Tm) :
    (∃ x, completes (opened c d k) t (encode x) ∧
      Well x ∧ quoteAt m (d+k) x = some out) ↔
    ∃ n v, eval n (Opening.extend k e) t = some v ∧
      (reify m v.val).map Subtype.val = some out := by
  have len : (opened c d k).length = c.length + k := by
    clear ht
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show opened c d (k+1) = .level (d+k) :: opened c d k by simp [opened, List.range_succ], List.length_cons, ih, Nat.add_assoc]
  constructor
  · rintro ⟨x,exec,well,q⟩
    obtain ⟨n,y,h,eq⟩ := (machine_iff (env.openMany k) (by rwa [len]) (opened_well ok d k)).mp exec
    obtain ⟨_,steps⟩ := has_steps h
    have same := well.injective _ (steps.well (opened_well ok d k)) eq
    subst y
    have p := open_evaluation env n k t ht
    rw [h] at p
    cases he : eval n (Opening.extend k e) t <;> rw [he] at p
    · cases p
    · cases p with | ok r => exact ⟨n,_,he,(quotation r m).symm.trans q⟩
  · rintro ⟨n,v,h,q⟩
    have p := open_evaluation env n k t ht
    rw [h] at p
    cases he : scala n (opened c d k) t <;> rw [he] at p
    · cases p
    · cases p with
      | ok r =>
        obtain ⟨_,steps⟩ := has_steps he
        exact ⟨_, (machine_iff (env.openMany k) (by rwa [len]) (opened_well ok d k)).mpr ⟨n,_,he,rfl⟩,
          steps.well (opened_well ok d k),
          (quotation r m).trans q⟩

end Tautic.Dependent.NbE.Closure