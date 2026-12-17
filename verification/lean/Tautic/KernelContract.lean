import Tautic.KernelEquality
import Tautic.KernelBlockStep

namespace Tautic.Kernel.Reduce
open Term
variable {r : Rules} {t u v : Term} {xs : Terms} {es ds : Edges}


-- Strip applications without looking into variables, binders or arguments.
def spine : Term → Terms → Term × Terms
  | node .app [(0,f),(0,x)], xs => spine f (x::xs)
  | t, xs => (t,xs)

theorem spine_eq (t : Term) (xs : Terms) :
    apps (spine t xs).1 (spine t xs).2 = apps t xs := by
  fun_induction spine t xs with
  | case1 _ _ _ ih => exact ih
  | case2 => rfl

def isCtor (t : Term) :=
  match (spine t []).1 with
  | node (.ctor _ _) [] => true
  | _ => false

theorem constructor_of (e : isCtor t) : Constructor t := by
  have h := spine_eq t []
  unfold isCtor at e
  split at e
  · rename_i f n eq
    rw [eq] at h
    exact ⟨f,n,_,h.symm⟩
  · contradiction

abbrev Move (r : Rules) (t : Term) := {u : Term // Step r t u}

def transport (t : Term) (p : Move r u) : Option (Move r t) :=
  if e : u == t then some ⟨p.val,eq_of_beq e ▸ p.property⟩ else none

def unpack : List Nat → Edges → Option (List Member)
  | [], [] => some []
  | k::ks, (_,a)::(_,b)::cs => do return (k,a,b)::(← unpack ks cs)
  | _, _ => none

def atGuard (r : Rules) (f : Term) (xs : Terms) : Option (Move r (apps f xs)) :=
  match f with
  | node (.fix k) [(0,_),(1,_)] =>
    match h : xs[k]? with
    | some x =>
      if c : isCtor x then
        some ⟨_,.root (.fixR h (constructor_of c))⟩
      else none
    | none => none
  | node (.group ks i) cs => do
    let ds ← unpack ks cs
    match e : ds[i]? with
    | none => none
    | some (k,_,_) =>
      match h : xs[k]? with
      | none => none
      | some x =>
        if c : isCtor x then
          transport (apps (node (.group ks i) cs) xs)
            (u := apps (group ds i) xs) ⟨_,.root (.groupR e h (constructor_of c))⟩
        else none
  | _ => none

def guarded (r : Rules) (t : Term) : Option (Move r t) := do
  let (f,xs) := spine t []
  transport t (← atGuard r f xs)

def eliminate (r : Rules) (f : String) (k : Nat) (ns : List String) (es : Edges) :
    Option (Move r (node (.cases f k ns) es)) := do
  let (m,s,bs) ← match es.drop k with
    | (_,m)::(_,s)::rest => some (m,s,ns.zip rest)
    | _ => none
  let (node (.ctor _ name) [],xs) := spine s [] | none
  let i ← r.parameters f
  let params := xs.take i
  let fs := xs.drop i
  if h : r.parameters f == some params.length then
    match e : bs.find? (fun c => c.1 == name) with
    | none => none
    | some (n,arity,b) =>
      if ok : n == name && arity == fs.length then
        let ps := (es.take k).map Prod.snd
        transport (node (.cases f k ns) es)
          (u := casesOn f ps m (apps (ctor f name) (params ++ fs)) bs)
          ⟨subst (replace fs) b,.root (.iota (eq_of_beq h) (by
            simp only [Bool.and_eq_true,beq_iff_eq] at ok
            rwa [ok.1,ok.2] at e))⟩
      else none
  else none

def contract (r : Rules) : (t : Term) → Option (Move r t)
  | node .app [(0,node .lam [(0,a),(1,b)]),(0,x)] => some ⟨_,.root (.beta a b x)⟩
  | node .letE [(0,a),(0,x),(1,b)] => some ⟨_,.root (.zeta a x b)⟩
  | node (.const f) [] =>
    match h : r.unfoldDef f with
    | none => none
    | some b => some ⟨b,.root (.delta h)⟩
  | node (.cases f k ns) es => eliminate r f k ns es
  | node (.intOp op) es =>
    match h : r.computeZ op (es.map Prod.snd) with
    | some v => transport _ (u := intOp op (es.map Prod.snd)) ⟨v,.root (.intR h)⟩
    | none => none
  | node (.strOp op) es =>
    match h : r.computeStr op (es.map Prod.snd) with
    | some v => transport _ (u := strOp op (es.map Prod.snd)) ⟨v,.root (.strR h)⟩
    | none =>
      match op, es with
      | .eq, [(0,x),(0,y)] =>
        if e : x == y then some ⟨ctor "Bool" "True",.root (by rw [← eq_of_beq e]; exact .strRefl x)⟩
        else none
      | _, _ => none
  | t => guarded r t

end Tautic.Kernel.Reduce
