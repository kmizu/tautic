/-! Run-time code with explicit moves, and two memories to run it in. -/
namespace Tautic.Owned

/-- `fault` is a memory error: a value is used after it was moved or freed, or freed twice.
`wrong` is a confusion that types exclude, and `out` means that the fuel was not enough.
`lost` is a call that borrows a function which can run only once. -/
inductive Res (α : Type) where
  | ok (a : α) | fault | wrong | out | lost

namespace Res
def bind {α β : Type} : Res α → (α → Res β) → Res β
  | ok a, f => f a
  | fault, _ => fault
  | wrong, _ => wrong
  | out, _ => out
  | lost, _ => lost
instance : Monad Res where
  pure := ok
  bind := bind
@[simp] theorem ok_bind {α β : Type} (a : α) (f : α → Res β) : (ok a >>= f) = f a := rfl
@[simp] theorem fault_bind {α β : Type} (f : α → Res β) : ((fault : Res α) >>= f) = fault := rfl
@[simp] theorem wrong_bind {α β : Type} (f : α → Res β) : ((wrong : Res α) >>= f) = wrong := rfl
@[simp] theorem out_bind {α β : Type} (f : α → Res β) : ((out : Res α) >>= f) = out := rfl
@[simp] theorem lost_bind {α β : Type} (f : α → Res β) : ((lost : Res α) >>= f) = lost := rfl
@[simp] theorem pure_ok {α : Type} (a : α) : (pure a : Res α) = ok a := rfl
end Res
open Res

/-- A stack slot and the fields that lead from it to a value. -/
abbrev Path := Nat × List Nat

inductive Arg where
  | word (n : Nat) | copy (x : Nat) | move (x : Nat)
  /-- The callee only reads the value. -/
  | lend (x : Nat)

mutual
/-- Variables count binders from the inside. -/
inductive Exp where
  | word (n : Nat)
  | copy (x : Nat)
  | move (x : Nat)
  | clone (x : Nat)
  | op (k : Nat) (xs : List Nat)
  | con (c : Nat) (args : List Arg)
  /-- The variable owns the value. What is left of it is freed after `b`. -/
  | own (e b : Exp)
  /-- Another name for the place of `x`. -/
  | alias (x : Nat) (b : Exp)
  /-- Frees what is left of `x` before `b`, as compiled code does before its last call. -/
  | free (x : Nat) (b : Exp)
  /-- Names the fields of `x` without moving them. The branches are for the constructors from `lo` on. -/
  | cases (x lo : Nat) (bs : Branches)
  | call (f : Nat) (args : List Arg)
  | fail
  | lost
inductive Branches where
  | nil
  | cons (fields : Nat) (b : Exp) (rest : Branches)
end

def Branches.get : Branches → Nat → Option (Nat × Exp)
  | .nil, _ => none
  | .cons n b _, 0 => some (n, b)
  | .cons _ _ r, k + 1 => r.get k
/-- The branch for constructor `c`, if the first one is for `lo`. -/
def Branches.from (bs : Branches) (lo c : Nat) : Option (Nat × Exp) := if c < lo then none else bs.get (c - lo)
theorem Branches.from_get {bs : Branches} {lo c jb} (h : bs.from lo c = some jb) : lo ≤ c ∧ bs.get (c - lo) = some jb := by
  unfold Branches.from at h
  split at h <;> simp_all

/-- `owned` has a flag for each parameter that the function frees or moves. -/
structure Def where
  owned : List Bool
  body : Exp

structure Prog where
  defs : List Def
  ops : Nat → List Nat → Nat

/-- What code can do with memory `M` that holds values `V`. -/
structure Mem (V M : Type) where
  word : Nat → V
  size : M → Nat
  push : M → V → M
  /-- Removes the last slot and frees what it owns. -/
  pop : Nat → M → Res M
  /-- Frees what slot `k` still owns. The slot stays. -/
  wipe : Nat → M → Nat → Res M
  copy : M → Path → Res Nat
  /-- The constructor and the number of fields. -/
  look : M → Path → Res (Nat × Nat)
  take : M → Path → Res (V × M)
  clone : Nat → M → Path → Res (V × M)
  alloc : M → Nat → List V → V × M

section
variable {V M : Type} (m : Mem V M)

def var (env : List Path) (x : Nat) : Res Path :=
  match env[x]? with
  | some p => ok p
  | none => wrong

def fieldsOf (p : Path) (n : Nat) : List Path := (List.range n).map fun k => (p.1, p.2 ++ [k])

def reads (env : List Path) (s : M) : List Nat → Res (List Nat)
  | [] => ok []
  | x :: xs => do
    let p ← var env x
    let k ← m.copy s p
    let ks ← reads env s xs
    ok (k :: ks)

/-- An argument that the receiver owns. -/
def give (env : List Path) (s : M) : Arg → Res (V × M)
  | .word n => ok (m.word n, s)
  | .copy x => do
    let p ← var env x
    let k ← m.copy s p
    ok (m.word k, s)
  | .move x => do
    let p ← var env x
    m.take s p
  | .lend _ => wrong

def gives (env : List Path) (s : M) : List Arg → Res (List V × M)
  | [] => ok ([], s)
  | a :: as => do
    let (v, s) ← give m env s a
    let (vs, s) ← gives env s as
    ok (v :: vs, s)

/-- Puts owned arguments into new slots. Returns the places of the parameters. -/
def pass (env : List Path) (s : M) : List Arg → Res (List Path × M)
  | [] => ok ([], s)
  | .lend x :: as => do
    let p ← var env x
    let (ps, s) ← pass env s as
    ok (p :: ps, s)
  | a :: as => do
    let (v, s) ← give m env s a
    let (ps, s') ← pass env (m.push s v) as
    ok ((m.size s, []) :: ps, s')

def pops (n : Nat) : Nat → M → Res M
  | 0, s => ok s
  | k + 1, s => do
    let s ← m.pop n s
    pops n k s

def eval (P : Prog) : Nat → Exp → List Path → M → Res (V × M)
  | 0, _, _, _ => out
  | n + 1, e, env, s =>
    match e with
    | .word k => ok (m.word k, s)
    | .copy x => do
      let p ← var env x
      let k ← m.copy s p
      ok (m.word k, s)
    | .move x => do
      let p ← var env x
      m.take s p
    | .clone x => do
      let p ← var env x
      m.clone n s p
    | .op k xs => do
      let ks ← reads m env s xs
      ok (m.word (P.ops k ks), s)
    | .con c as => do
      let (vs, s) ← gives m env s as
      ok (m.alloc s c vs)
    | .own e b => do
      let (v, s) ← eval P n e env s
      let (r, s) ← eval P n b ((m.size s, []) :: env) (m.push s v)
      let s ← m.pop n s
      ok (r, s)
    | .alias x b => do
      let p ← var env x
      eval P n b (p :: env) s
    | .free x b => do
      let p ← var env x
      let s ← m.wipe n s p.1
      eval P n b env s
    | .cases x lo bs => do
      let p ← var env x
      let (c, k) ← m.look s p
      match bs.from lo c with
      | some (j, b) => if j = k then eval P n b (fieldsOf p k ++ env) s else wrong
      | none => wrong
    | .call f as =>
      match P.defs[f]? with
      | none => wrong
      | some d => do
        let (ps, s') ← pass m env s as
        let (r, s'') ← eval P n d.body ps s'
        let s ← pops m n (m.size s'' - m.size s) s''
        ok (r, s)
    | .fail => wrong
    | .lost => lost
end

/-! ## Values as trees

Here a value cannot be shared, so the only memory error is the use of a moved value. -/

/-- `nil` and `cons` make the lists of fields, and the stack. -/
inductive Tree where
  | word (n : Nat) | gone | node (c : Nat) (fields : Tree) | nil | cons (h t : Tree)

namespace Tree
def isVal : Tree → Bool
  | nil | cons _ _ => false
  | _ => true
def size : Tree → Nat
  | cons _ t => t.size + 1
  | _ => 0
def idx : Tree → Nat → Res Tree
  | cons h _, 0 => ok h
  | cons _ t, k + 1 => t.idx k
  | _, _ => wrong
def set : Tree → Nat → Tree → Tree
  | cons _ t, 0, u => cons u t
  | cons h t, k + 1, u => cons h (t.set k u)
  | t, _, _ => t
def add : Tree → Tree → Tree
  | cons h t, u => cons h (t.add u)
  | _, u => cons u nil
def init : Tree → Tree
  | cons _ nil => nil
  | cons h t => cons h t.init
  | t => t
def ofList : List Tree → Tree
  | [] => nil
  | t :: ts => cons t (ofList ts)
/-- Nothing was moved out. -/
def whole : Tree → Bool
  | gone => false
  | node _ fs => fs.whole
  | cons h t => h.whole && t.whole
  | _ => true

def walk : Tree → List Nat → Res Tree
  | t, [] => ok t
  | node _ fs, k :: p => do (← fs.idx k).walk p
  | gone, _ :: _ => fault
  | _, _ :: _ => wrong
def at' (s : Tree) (p : Path) : Res Tree := do (← s.idx p.1).walk p.2

/-- The value at a place, and what is left. -/
def cut : Tree → List Nat → Res (Tree × Tree)
  | gone, [] => fault
  | t, [] => ok (t, gone)
  | node c fs, k :: p => do
    let w ← fs.idx k
    let (u, w) ← w.cut p
    ok (u, node c (fs.set k w))
  | gone, _ :: _ => fault
  | _, _ :: _ => wrong

def asWord : Tree → Res Nat
  | word n => ok n
  | gone => fault
  | _ => wrong
/-- Constructors without fields are words. -/
def asCon : Tree → Res (Nat × Nat)
  | word n => ok (n, 0)
  | node c fs => ok (c, fs.size)
  | gone => fault
  | _ => wrong
end Tree

def trees : Mem Tree Tree where
  word := .word
  size := Tree.size
  push := .add
  pop _ s := match s with
    | .cons _ _ => ok s.init
    | _ => wrong
  wipe _ s k := do
    let _ ← s.idx k
    ok (s.set k .gone)
  copy s p := do (← s.at' p).asWord
  look s p := do (← s.at' p).asCon
  take s p := do
    let w ← s.idx p.1
    let (u, w) ← w.cut p.2
    ok (u, s.set p.1 w)
  clone _ s p := do
    let t ← s.at' p
    if t.whole then ok (t, s) else fault
  alloc s c ts := (.node c (.ofList ts), s)

/-! ## Values in a heap -/

inductive Val where
  | word (n : Nat) | gone | ptr (a : Nat)

abbrev Cells := Nat → Option (Nat × List Val)

def Cells.put (H : Cells) (a : Nat) (c : Option (Nat × List Val)) : Cells := fun b => if b = a then c else H b

/-- Addresses from `next` on were never used. An address is not used again, so that every use
of a freed block is a fault. -/
structure Heap where
  cells : Cells
  next : Nat
  stack : List Val

def idx (vs : List Val) (k : Nat) : Res Val :=
  match vs[k]? with
  | some v => ok v
  | none => wrong

def load (H : Cells) (a : Nat) : Res (Nat × List Val) :=
  match H a with
  | some c => ok c
  | none => fault

def walk (H : Cells) : Val → List Nat → Res Val
  | v, [] => ok v
  | .ptr a, k :: p => do
    let c ← load H a
    walk H (← idx c.2 k) p
  | .gone, _ :: _ => fault
  | .word _, _ :: _ => wrong

/-- Takes the value at a place. Also returns what the first place holds afterwards. -/
def cut (H : Cells) : Val → List Nat → Res (Val × Val × Cells)
  | .gone, [] => fault
  | v, [] => ok (v, .gone, H)
  | .ptr a, k :: p => do
    let c ← load H a
    let w ← idx c.2 k
    let (u, w, H) ← cut H w p
    ok (u, .ptr a, H.put a (some (c.1, c.2.set k w)))
  | .gone, _ :: _ => fault
  | .word _, _ :: _ => wrong

/-- Frees all blocks that the values own. -/
def drop : Nat → Cells → List Val → Res Cells
  | 0, _, _ => out
  | _ + 1, H, [] => ok H
  | n + 1, H, .ptr a :: vs => do
    let c ← load H a
    let H ← drop n (H.put a none) c.2
    drop n H vs
  | n + 1, H, _ :: vs => drop n H vs

def dup : Nat → Cells → Nat → List Val → Res (List Val × Cells × Nat)
  | 0, _, _, _ => out
  | _ + 1, H, i, [] => ok ([], H, i)
  | n + 1, H, i, .word k :: vs => do
    let (vs, H, i) ← dup n H i vs
    ok (.word k :: vs, H, i)
  | _ + 1, _, _, .gone :: _ => fault
  | n + 1, H, i, .ptr a :: vs => do
    let c ← load H a
    let (ws, H, b) ← dup n H i c.2
    let (vs, H, i) ← dup n (H.put b (some (c.1, ws))) (b + 1) vs
    ok (.ptr b :: vs, H, i)

def heap : Mem Val Heap where
  word := .word
  size s := s.stack.length
  push s v := { s with stack := s.stack ++ [v] }
  pop n s := match s.stack.getLast? with
    | some v => do
      let H ← drop n s.cells [v]
      ok { s with cells := H, stack := s.stack.dropLast }
    | none => wrong
  wipe n s k := do
    let v ← idx s.stack k
    let H ← drop n s.cells [v]
    ok { s with cells := H, stack := s.stack.set k .gone }
  copy s p := do
    match ← walk s.cells (← idx s.stack p.1) p.2 with
    | .word n => ok n
    | .gone => fault
    | .ptr _ => wrong
  look s p := do
    match ← walk s.cells (← idx s.stack p.1) p.2 with
    | .word n => ok (n, 0)
    | .gone => fault
    | .ptr a => do
      let c ← load s.cells a
      ok (c.1, c.2.length)
  take s p := do
    let v ← idx s.stack p.1
    let (u, w, H) ← cut s.cells v p.2
    ok (u, { s with cells := H, stack := s.stack.set p.1 w })
  clone n s p := do
    let v ← walk s.cells (← idx s.stack p.1) p.2
    let (vs, H, i) ← dup n s.cells s.next [v]
    match vs with
    | [v] => ok (v, { s with cells := H, next := i })
    | _ => wrong
  alloc s c vs := (.ptr s.next, { s with cells := s.cells.put s.next (some (c, vs)), next := s.next + 1 })

/-! ## The checker -/

/-- Whether `p` starts with `q`. -/
def starts (q p : List Nat) : Bool := q.isPrefixOf p

/-- The value itself is still there, but fields may be missing. -/
def present (M : List Path) (p : Path) : Bool := M.all fun m => !(m.1 == p.1 && starts m.2 p.2)
/-- No part of the value was moved. -/
def intact (M : List Path) (p : Path) : Bool := M.all fun m => !(m.1 == p.1 && (starts m.2 p.2 || starts p.2 m.2))

/-- `Γ` has the place of each variable, as a root and fields. `own` says which roots the code may move. -/
structure Ctx where
  own : List Bool
  Γ : List Path

def Ctx.fields (C : Ctx) (p : Path) (n : Nat) : Ctx := { C with Γ := fieldsOf p n ++ C.Γ }

def checkMove (C : Ctx) (M : List Path) (x : Nat) : Option (List Path) := do
  let p ← C.Γ[x]?
  if C.own[p.1]? = some true ∧ intact M p then some (p :: M) else none

def checkRead (C : Ctx) (M : List Path) (x : Nat) : Bool := (C.Γ[x]?).any (present M)
def checkLend (C : Ctx) (M : List Path) (x : Nat) : Bool := (C.Γ[x]?).any (intact M)

def checkArgs (C : Ctx) (M : List Path) : List Arg → Option (List Path)
  | [] => some M
  | .word _ :: as | .lend _ :: as => checkArgs C M as
  | .copy x :: as => if checkRead C M x then checkArgs C M as else none
  | .move x :: as => do checkArgs C (← checkMove C M x) as

def Arg.gives : Arg → Bool
  | .lend _ => false
  | _ => true
def lends (C : Ctx) (M : List Path) : Arg → Bool
  | .lend x => checkLend C M x
  | _ => true

/-- The places of both lists. Each branch repeats the places from before it, which count only once. -/
def join (A B : List Path) : List Path := A.filter (!B.contains ·) ++ B

mutual
/-- Returns the places that `e` may have moved, together with `M`. `sig` has the flags of the functions. -/
def check (sig : List (List Bool)) (C : Ctx) (M : List Path) : Exp → Option (List Path)
  | .word _ | .fail | .lost => some M
  | .copy x => if checkRead C M x then some M else none
  | .move x => checkMove C M x
  | .clone x => if checkLend C M x then some M else none
  | .op _ xs => if xs.all (checkRead C M) then some M else none
  | .con _ as => if as.all Arg.gives then checkArgs C M as else none
  | .own e b => do
    let M ← check sig C M e
    let M ← check sig ⟨C.own ++ [true], (C.own.length, []) :: C.Γ⟩ M b
    some (M.filter fun m => m.1 < C.own.length)
  | .alias x b => do
    let p ← C.Γ[x]?
    check sig { C with Γ := p :: C.Γ } M b
  | .free x b => do
    let p ← C.Γ[x]?
    if C.own[p.1]? = some true ∧ p.2 = [] then check sig C (p :: M) b else none
  | .cases x _ bs => do
    let p ← C.Γ[x]?
    if present M p then checks sig C M p bs else none
  | .call f as => do
    let M ← checkArgs C M as
    if sig[f]? = some (as.map Arg.gives) ∧ as.all (lends C M) then some M else none
/-- After the branches, a place counts as moved if one of them moved it. -/
def checks (sig : List (List Bool)) (C : Ctx) (M : List Path) (p : Path) : Branches → Option (List Path)
  | .nil => some M
  | .cons n b r => do some (join (← check sig (C.fields p n) M b) (← checks sig C M p r))
end

def Prog.sig (P : Prog) : List (List Bool) := P.defs.map (·.owned)

def Def.check (sig : List (List Bool)) (d : Def) : Bool :=
  (Owned.check sig ⟨d.owned, (List.range d.owned.length).map (·, [])⟩ [] d.body).isSome

def Prog.check (P : Prog) : Bool := P.defs.all (Def.check P.sig)

end Tautic.Owned
