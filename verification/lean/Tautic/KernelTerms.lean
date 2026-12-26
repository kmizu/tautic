import Tautic.Rules

/- Nameless core with explicit binder counts on edges. No budget, evaluator
   or typing premise is involved in the definition of strong normalization.
   Occurrences under binders, types, motives and certificates all count. -/
namespace Tautic.Kernel

inductive ZOp where
  | neg | add | sub | mul | div | rem | mod | eq | le | lt
  deriving DecidableEq, Repr

inductive StrOp where
  | concat | len | eq | contains | slice | fromZ | isZ | toZ | indexOf | replace | trim | startsWith
  | codeAt | fromCode
  deriving DecidableEq, Repr

inductive Head where
  | sort (s : SortK)
  | const (name : String)
  | ind (family : String)
  | ctor (family name : String)
  | pi | lam | app | letE
  | cases (family : String) (params : Nat) (names : List String)
  | fix (guard : Nat)
  | group (guards : List Nat) (selected : Nat)
  | intTy | intLit (v : Int) | intOp (op : ZOp)
  | farkas (main aux : List Int)
  | strTy | strLit (v : String) | strOp (op : StrOp)
  deriving Repr

inductive Term where
  | var (i : Nat)
  | node (tag : Head) (children : List (Nat × Term))
  deriving Repr

abbrev Edges := List (Nat × Term)
abbrev plain (t : Term) : Nat × Term := (0,t)
abbrev bindOne (t : Term) : Nat × Term := (1,t)
abbrev Terms := List Term

open Term

def sort (s : SortK) := node (.sort s) []
def const (f : String) := node (.const f) []
def ind (f : String) := node (.ind f) []
def ctor (f name : String) := node (.ctor f name) []
def pi (a b : Term) := node .pi [plain a,bindOne b]
def lam (a b : Term) := node .lam [plain a,bindOne b]
def app (f x : Term) := node .app [plain f,plain x]
def letE (a x b : Term) := node .letE [plain a,plain x,bindOne b]
def apps (f : Term) (xs : Terms) := xs.foldl app f
abbrev Branch := String × Nat × Term
def casesOn (f : String) (ps : Terms) (m s : Term) (bs : List Branch) :=
  node (.cases f ps.length (bs.map Prod.fst))
    (ps.map plain ++ [plain m,plain s] ++ bs.map Prod.snd)

abbrev Member := Nat × Term × Term
def fix (i : Nat) (a b : Term) := node (.fix i) [plain a,bindOne b]
def group (ms : List Member) (sel : Nat) :=
  node (.group (ms.map Prod.fst) sel)
    (ms.flatMap fun (_,a,b) => [plain a,(ms.length,b)])
def intTy := node .intTy []
def intLit (v : Int) := node (.intLit v) []
def strTy := node .strTy []
def strLit (v : String) := node (.strLit v) []
def intOp (op : ZOp) (xs : Terms) := node (.intOp op) (xs.map plain)
def strOp (op : StrOp) (xs : Terms) := node (.strOp op) (xs.map plain)
def farkas (target : Term) (xs ys : List (Term × Int)) :=
  node (.farkas (xs.map Prod.snd) (ys.map Prod.snd))
    ((target :: (xs ++ ys).map Prod.fst).map plain)

-- A universal induction principle with one hypothesis per direct child.
theorem structural {P : Term → Prop} (v : ∀ i, P (var i))
    (n : ∀ h cs, (∀ e ∈ cs, P e.2) → P (node h cs)) (t : Term) : P t := by
  cases t with
  | var i => exact v i
  | node h cs =>
    apply n
    intro e he
    exact structural v n e.2
termination_by sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem he; cases e; simp_all only [Prod.mk.sizeOf_spec, Term.node.sizeOf_spec]; omega

abbrev Ren := Nat → Nat
abbrev Sub := Nat → Term

def up (k : Nat) (r : Ren) (i : Nat) := if i < k then i else r (i-k) + k
mutual
  def transform {E : Type} (v : E → Nat → Term) (push : Nat → E → E) (r : E) : Term → Term
    | var i => v r i
    | node h cs => node h (children v push r cs)
  def children {E : Type} (v : E → Nat → Term) (push : Nat → E → E) (r : E) : Edges → Edges
    | [] => []
    | e::es => edge v push r e :: children v push r es
  def edge {E : Type} (v : E → Nat → Term) (push : Nat → E → E) (r : E) : Nat × Term → Nat × Term
    | (k,t) => (k,transform v push (push k r) t)
end

theorem trans_node {E : Type} (v : E → Nat → Term) (push : Nat → E → E) (r : E) (h cs) :
    transform v push r (node h cs) =
      node h (cs.map fun e => (e.1,transform v push (push e.1 r) e.2)) := by
  rw [transform]
  congr 1
  induction cs with
  | nil => rfl
  | cons e es ih => cases e; simp only [children, edge, List.map_cons, ih]

abbrev rename := transform (fun (r : Ren) i => var (r i)) up
def lift (k : Nat) (σ : Sub) (i : Nat) :=
  if i < k then var i else rename (· + k) (σ (i-k))
abbrev subst := transform (fun (σ : Sub) i => σ i) lift

def replace (xs : Terms) (i : Nat) := xs.reverse[i]?.getD (var (i-xs.length))
def inst (b x : Term) := subst (replace [x]) b

def inScope (d : Nat) : Term → Prop
  | var i => i < d
  | node _ cs => ∀ e ∈ cs, inScope (d + e.1) e.2
termination_by t => sizeOf t
decreasing_by
  rename_i e he
  have := List.sizeOf_lt_of_mem he
  cases e; simp_all only [Prod.mk.sizeOf_spec, Term.node.sizeOf_spec]; omega

theorem rename_id (t : Term) : rename id t = t := by
  induction t using structural with
  | v => rfl
  | n h cs ih =>
    unfold rename at *
    rw [trans_node]
    congr 1
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro e he
    rw [show up e.1 id = id by funext i; simp [up]; omega, ih e he]
    rfl

theorem subst_id (t : Term) : subst var t = t := by
  induction t using structural with
  | v => rfl
  | n h cs ih =>
    unfold subst at *
    rw [trans_node]
    congr 1
    have eq (k) : lift k var = var := by
      funext i; simp [lift, rename, transform]; omega
    exact (List.map_congr_left (g := id) (fun e he => by rw [eq, ih e he]; rfl)).trans (List.map_id _)

theorem ren_node (r h cs) :
    rename r (node h cs) = node h (cs.map fun e => (e.1,rename (up e.1 r) e.2)) :=
  trans_node _ _ _ _ _

theorem sub_node (σ h cs) :
    subst σ (node h cs) = node h (cs.map fun e => (e.1,subst (lift e.1 σ) e.2)) :=
  trans_node _ _ _ _ _

theorem sr (t : Term) (σ : Sub) (r : Ren) :
    subst σ (rename r t) = subst (σ ∘ r) t := by
  induction t using structural generalizing σ r with
  | v => rfl
  | n h cs ih =>
    have law (k) : lift k σ ∘ up k r = lift k (σ ∘ r) := by
      funext i
      by_cases hi : i < k
      · simp [up, lift, hi]
      · simp [up, lift, hi]; omega
    rw [ren_node, sub_node, List.map_map, sub_node]
    congr 1
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply, ih e he, law]

theorem lift_zero (σ : Sub) : lift 0 σ = σ := by
  funext i
  simp only [lift, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
  exact rename_id _

theorem drop_shift (t x : Term) :
    subst (lift 0 (replace [x])) (rename Nat.succ t) = t := by
  rw [lift_zero, sr]
  have eq : replace [x] ∘ Nat.succ = var := by
    funext i
    simp [replace]
  rw [eq, subst_id]

end Tautic.Kernel
