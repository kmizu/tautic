import Tautic.KernelEmbedding

/- Syntactic annotations for higher-order dependent products. Evidence in
   Prop has one semantic value. Predicates can still have arbitrary higher
   kinds and can be applied to proof arguments in the original syntax. -/
namespace Tautic.Kernel.CC

inductive K where
  | one | prop | arr (a b : K)
  deriving DecidableEq

mutual
  inductive Expr : K → Type where
    | default (k) : Expr k
    | var (k) (i : Nat) : Expr k
    | app {k l} (f : Expr (.arr k l)) (x : Expr k) : Expr l
    | lam (k) {l} (b : Expr l) : Expr (.arr k l)
    | all {k} (a : Form k) (b : Expr .prop) : Expr .prop

  inductive Form : K → Type where
    | el (p : Expr .prop) : Form .one
    | prop : Form .prop
    | prod {k l} (a : Form k) (b : Form l) : Form (.arr k l)
end

def Value (r : Rules) : K → Type
  | .one => Unit
  | .prop => Candidate r
  | .arr a b => Value r a → Value r b

variable {r : Rules} {k l : K}

def point (r : Rules) : ∀ k, Value r k
  | .one => ()
  | .prop => Candidate.top r
  | .arr _ b => fun _ => point r b

abbrev Env (X : K → Type) := ∀ k, Nat → X k
abbrev Val (r : Rules) := Env (Value r)

def slot {X : K → Type} (base : ∀ l, X l) {k} (v : X k) (l : K) : X l :=
  if h : k = l then h ▸ v else base l

def push {X : K → Type} (base : ∀ l, X l) (ρ : Env X) {k} (v : X k) : Env X :=
  fun l i => match i with
  | 0 => slot base v l
  | j+1 => ρ l j

theorem push_zero {X : K → Type} (base : ∀ l, X l) (ρ : Env X) (v : X k) :
    push base ρ v k 0 = v := by simp [push,slot]

abbrev add (ρ : Val r) {k} (v : Value r k) := push (point r) ρ v

mutual
  def eval (ρ : Val r) : {k : K} → Expr k → Value r k
    | _, .default k => point r k
    | _, .var k i => ρ k i
    | _, .app f x => (eval ρ f) (eval ρ x)
    | _, .lam k b => fun (x : Value r k) => eval (add ρ x) b
    | _, .all a b => Candidate.inter fun x =>
        Model.arrow (interp ρ a x) (eval (add ρ x) b)

  def interp (ρ : Val r) : {k : K} → Form k → Value r k → Candidate r
    | _, .el p, _ => eval ρ p
    | _, .prop, _ => .top r
    | _, .prod a b, f => Candidate.inter fun x =>
        Model.arrow (interp ρ a x) (interp (add ρ x) b (f x))
end

mutual
  def ren (f : Ren) : {k : K} → Expr k → Expr k
    | _, .default k => .default k
    | _, .var k i => .var k (f i)
    | _, .app g x => .app (ren f g) (ren f x)
    | _, .lam k b => .lam k (ren (up 1 f) b)
    | _, .all a b => .all (renF f a) (ren (up 1 f) b)
  def renF (f : Ren) : {k : K} → Form k → Form k
    | _, .el p => .el (ren f p)
    | _, .prop => .prop
    | _, .prod a b => .prod (renF f a) (renF (up 1 f) b)
end

def liftE (σ : Env Expr) : Env Expr
  | k, 0 => .var k 0
  | k, i+1 => ren Nat.succ (σ k i)

mutual
  def sub (σ : Env Expr) : {k : K} → Expr k → Expr k
    | _, .default k => .default k
    | _, .var k i => σ k i
    | _, .app f x => .app (sub σ f) (sub σ x)
    | _, .lam k b => .lam k (sub (liftE σ) b)
    | _, .all a b => .all (subF σ a) (sub (liftE σ) b)
  def subF (σ : Env Expr) : {k : K} → Form k → Form k
    | _, .el p => .el (sub σ p)
    | _, .prop => .prop
    | _, .prod a b => .prod (subF σ a) (subF (liftE σ) b)
end

def single (x : Expr k) : Env Expr := push Expr.default Expr.var x

def pull (ρ : Val r) (f : Ren) : Val r := fun k i => ρ k (f i)

theorem pull_add (ρ : Val r) (f : Ren) (x : Value r k) :
    pull (add ρ x) (up 1 f) = add (pull ρ f) x := by
  funext l i; cases i with
  | zero => rfl
  | succ i => simp [pull,up,add,push]

mutual
  theorem eval_ren {k : K} (ρ : Val r) (f : Ren) (e : Expr k) :
      eval ρ (ren f e) = eval (pull ρ f) e := by
    match e with
    | .default _ | .var _ _ => rfl
    | .app g x => simp only [ren,eval,eval_ren ρ f g,eval_ren ρ f x]
    | .lam k b =>
      simp only [ren,eval]
      funext x
      rw [eval_ren (add ρ x) _ b, pull_add]
    | .all a b =>
      simp only [ren,eval]
      congr 1
      funext x
      rw [interp_ren ρ f a, eval_ren (add ρ x) _ b,pull_add]

  theorem interp_ren {k : K} (ρ : Val r) (f : Ren) (a : Form k) :
      interp ρ (renF f a) = interp (pull ρ f) a := by
    match a with
    | .prop => rfl
    | .el p => funext x; exact eval_ren ρ f p
    | .prod a b =>
      funext g
      simp only [renF,interp]
      congr 1
      funext x
      rw [interp_ren ρ f a,interp_ren (add ρ x) _ b,pull_add]
end

def readEnv (ρ : Val r) (σ : Env Expr) : Val r := fun k i => eval ρ (σ k i)

theorem read_lift (ρ : Val r) (σ : Env Expr) (x : Value r k) :
    readEnv (add ρ x) (liftE σ) = add (readEnv ρ σ) x := by
  funext l i
  cases i with
  | zero => rfl
  | succ i => exact eval_ren (add ρ x) Nat.succ (σ l i)

theorem read_single (ρ : Val r) (x : Expr k) :
    readEnv ρ (single x) = add ρ (eval ρ x) := by
  funext l i
  cases i with
  | zero =>
    by_cases h : k = l
    · cases h; simp [readEnv,single,add,push_zero]
    · simp [readEnv,single,add,push,slot,h,eval]
  | succ => rfl

mutual
  theorem eval_sub {k : K} (ρ : Val r) (σ : Env Expr) (e : Expr k) :
      eval ρ (sub σ e) = eval (readEnv ρ σ) e := by
    match e with
    | .default _ | .var _ _ => rfl
    | .app g x => simp only [sub,eval,eval_sub ρ σ g,eval_sub ρ σ x]
    | .lam k b =>
      simp only [sub,eval]
      funext x
      rw [eval_sub (add ρ x) _ b,read_lift]
    | .all a b =>
      simp only [sub,eval]
      congr 1
      funext x
      rw [interp_sub ρ σ a,eval_sub (add ρ x) _ b,read_lift]

  theorem interp_sub {k : K} (ρ : Val r) (σ : Env Expr) (a : Form k) :
      interp ρ (subF σ a) = interp (readEnv ρ σ) a := by
    match a with
    | .prop => rfl
    | .el p => funext x; exact eval_sub ρ σ p
    | .prod a b =>
      funext g
      simp only [subF,interp]
      congr 1
      funext x
      rw [interp_sub ρ σ a,interp_sub (add ρ x) _ b,read_lift]
end

theorem beta (ρ : Val r) (x : Expr k) (b : Expr l) :
    eval ρ (.app (.lam k b) x) = eval ρ (sub (single x) b) := by
  rw [eval_sub,read_single]; rfl

theorem eta (ρ : Val r) (f : Expr (.arr k l)) :
    eval ρ (.lam k (.app (ren Nat.succ f) (.var k 0))) = eval ρ f := by
  funext x
  simp only [eval,eval_ren,add,push_zero]
  rfl

end Tautic.Kernel.CC
