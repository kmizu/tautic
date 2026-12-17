import Tautic.KernelMachineOrder

namespace Tautic.Kernel.Machine
open Term
variable {r : Rules} {t u v x y z f a b : Term} {h : Head} {es ds : Edges}
  {σ : Sub} {k : Nat}

-- Function and product values suspend the body with the environment
-- at the binder. A neutral or constructor spine stores its residual term.
inductive Value where
  | lambda (domain : Term) (env : Sub) (body : Term)
  | product (domain : Term) (env : Sub) (body : Term)
  | residual (t : Term)

def Value.term : Value → Term
  | .lambda a σ b => lam a (subst (lift 1 σ) b)
  | .product a σ b => pi a (subst (lift 1 σ) b)
  | .residual t => t

structure Answer (r : Rules) (t : Term) where
  value : Value
  steps : Steps r t value.term

abbrev Engine (r : Rules) (parent : Term) :=
  (j : Job r) → Before r j.term parent → Answer r j.term

variable {parent : Term}

def resume (go : Engine r parent) (p : SN r parent) (s : Steps r parent t)
    (τ : Sub) (b : Term) (q : Step r t (subst τ b)) : Answer r parent :=
  let j : Job r := ⟨τ,b,(sn_steps p s).inv q⟩
  let a := go j (before_step s q)
  ⟨a.value,(s.tail q).trans a.steps⟩

def force (go : Engine r parent) (p : SN r parent) (s : Steps r parent t) : Answer r parent :=
  match Reduce.contract r t with
  | none => ⟨.residual t,s⟩
  | some q => resume go p s var q.val (by rw [subst_id]; exact q.property)

theorem beta (σ : Sub) (a b x : Term) :
    Step r (app (Value.lambda a σ b).term x) (subst (Model.push σ x) b) := by
  rw [← Model.inst_lift]
  exact .root (.beta _ _ _)

def applyValue (go : Engine r parent) (p : SN r parent) (f : Value) (x : Term)
    (s : Steps r parent (app f.term x)) : Answer r parent :=
  match f with
  | .lambda _ σ b => resume go p s (Model.push σ x) b (beta _ _ _ _)
  | .product .. | .residual _ => force go p s

def edges (σ : Sub) (es : Edges) :=
  es.map fun e => (e.1,subst (lift e.1 σ) e.2)

theorem node_sub (σ h es) : subst σ (node h es) = node h (edges σ es) := sub_node _ _ _

structure Children (r : Rules) (es : Edges) where
  items : Edges
  steps : Parallel r es items

def arguments (go : Engine r parent) (σ : Sub) (strict : Nat → Bool) :
    (j : Nat) → (es : Edges) →
    (∀ e ∈ edges σ es, SN r e.2 ∧ Before r e.2 parent) → Children r (edges σ es)
  | _, [], _ => ⟨[],.nil⟩
  | j, (k,x)::es, h =>
    let more := arguments go σ strict (j+1) es (fun e he => h e (List.mem_cons_of_mem _ he))
    if k == 0 && strict j then
      let q := h (k,subst (lift k σ) x) List.mem_cons_self
      let a := go ⟨lift k σ,x,q.1⟩ q.2
      ⟨(k,a.value.term)::more.items,.cons a.steps more.steps⟩
    else ⟨(k,subst (lift k σ) x)::more.items,.cons .refl more.steps⟩

-- Match branches are closures even when they bind zero fields.
def strict : Head → Nat → Bool
  | .cases _ k _, j => j < k + 2
  | .group _ _, j => j % 2 == 0
  | _, _ => true

def fallback (σ : Sub) (h : Head) (es : Edges)
    (p : SN r (subst σ (node h es))) (go : Engine r (subst σ (node h es))) :=
  let args := arguments go σ (strict h) 0 es (by
    intro e he
    rw [node_sub] at p ⊢
    exact ⟨child_sn p he,before_child .refl he⟩)
  force go p (t := node h args.items) (by
    rw [node_sub]
    exact Reduce.attach args.steps h [])

end Tautic.Kernel.Machine
