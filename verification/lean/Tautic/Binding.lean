import Std

namespace Tautic.Binding

-- One edge per immediate subterm, labelled by the number of newly bound variables.
-- This accommodates arbitrary branch arities, mutual blocks and witness vectors.
inductive Tree where
  | var (i : Nat)
  | node (tag : Nat) (count : Nat) (bind : Fin count → Nat) (child : Fin count → Tree)

def inScope (depth : Nat) : Tree → Prop
  | .var i => i < depth
  | .node _ _ bs ts => ∀ j, inScope (depth + bs j) (ts j)

def shift (δ cut : Nat) : Tree → Tree
  | .var i => .var (if i ≥ cut then i + δ else i)
  | .node k n bs ts => .node k n bs fun j => shift δ (cut + bs j) (ts j)

def inst (args : List Tree) (depth : Nat) : Tree → Tree
  | .var i =>
    if lo : i < depth then .var i
    else if h : i < depth + args.length then
      shift depth 0 (args[args.length - 1 - (i-depth)]'(by omega))
    else .var (i - args.length)
  | .node k n bs ts => .node k n bs fun j => inst args (depth + bs j) (ts j)

theorem shift_inScope (t : Tree) (δ depth cut : Nat) (h : inScope depth t) :
    inScope (depth + δ) (shift δ cut t) := by
  induction t generalizing depth cut with
  | var i => simp [shift, inScope] at *; split <;> omega
  | node k n bs ts ih =>
    simp only [inScope, shift] at *
    intro j
    rw [Nat.add_right_comm]
    exact ih j _ _ (h j)

theorem inst_inScope (t : Tree) (args : List Tree) (outer d : Nat)
    (ok : ∀ a ∈ args, inScope outer a)
    (h : inScope (outer + d + args.length) t) : inScope (outer + d) (inst args d t) := by
  induction t generalizing d with
  | var i =>
    simp only [inScope, inst] at *
    split
    · simp [inScope]; omega
    · split
      · apply shift_inScope; apply ok; exact List.getElem_mem _
      · simp [inScope]; omega
  | node k n bs ts ih =>
    simp only [inScope, inst] at *
    intro j
    rw [Nat.add_assoc]
    apply ih
    rw [show outer + (d + bs j) + args.length = outer + d + args.length + bs j by omega]
    exact h j

theorem inst_shift (t : Tree) (args : List Tree) (d : Nat) :
    inst args d (shift args.length d t) = t := by
  induction t generalizing d with
  | var i =>
    simp only [shift, inst]
    by_cases hi : i ≥ d
    · simp [hi, show ¬ i + args.length < d by omega, show ¬ i + args.length < d + args.length by omega]
    · simp [hi, show i < d by omega]
  | node k n bs ts ih =>
    simp only [shift, inst, ih]

theorem shift_zero (t : Tree) (d : Nat) : shift 0 d t = t := by
  induction t generalizing d with
  | var i => simp [shift]
  | node k n bs ts ih => simp only [shift, ih]

theorem beta_identity (t : Tree) : inst [t] 0 (.var 0) = t := by
  simp [inst, shift_zero]

def bound (d i : Nat) := decide (i < d)

theorem bound_exact (d i : Nat) : bound d i = true ↔ inScope d (.var i) := by
  simp [bound, inScope]

end Tautic.Binding
