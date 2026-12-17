import Tautic.KernelMachineEval

namespace Tautic.Kernel.Machine
open Term
variable {r : Rules} {t u v x y z f a b : Term} {h : Head} {es ds : Edges}
  {σ : Sub} {k : Nat}

abbrev Result (r : Rules) (t : Term) := {u : Term // Steps r t u ∧ Join.Normal r u}

abbrev Reader (r : Rules) (parent : Term) :=
  (j : Job r) → Before r j.term parent → Result r j.term

structure Quoted (r : Rules) (es : Edges) extends Children r es where
  normal : ∀ e ∈ items, Join.Normal r e.2

variable {parent : Term}

def readEdges (go : Reader r parent) :
    (es : Edges) → (∀ e ∈ es, SN r e.2 ∧ Before r e.2 parent) → Quoted r es
  | [], _ => ⟨⟨[],.nil⟩,by simp⟩
  | (k,x)::es, h =>
    let ⟨p,q⟩ := h (k,x) List.mem_cons_self
    let j := Job.raw p
    let z := go j (by rw [Job.raw_term]; exact q)
    let zs := readEdges go es (fun e he => h e (List.mem_cons_of_mem _ he))
    ⟨⟨(k,z.val)::zs.items,.cons (by simpa only [j,Job.raw_term] using z.property.1) zs.steps⟩,
      List.forall_mem_cons.mpr ⟨z.property.2,zs.normal⟩⟩

theorem inert (n : ∀ e ∈ es, Join.Normal r e.2) (p : Reduce.contract r (node h es) = none) :
    Join.Normal r (node h es) := by
  intro y s
  rcases s.nodeInv with u | ⟨_,rfl,e⟩
  · have q := Reduce.root_ok u
    rw [p] at q; contradiction
  · clear p s
    induction e with
    | head s => exact n _ List.mem_cons_self _ s
    | tail _ ih => exact ih (List.forall_mem_cons.mp n).2

-- A final root test matters for non-linear rules, e.g. when quotation
-- makes two previously different arguments of string equality identical.
def complete (go : Reader r parent) (sn : SN r parent)
    (p : Steps r parent (node h es)) (qs : Quoted r es) : Result r parent :=
  let red := p.trans (Reduce.attach qs.steps h [])
  match e : Reduce.contract r (node h qs.items) with
  | none => ⟨_,red,inert qs.normal e⟩
  | some q =>
    let j := Job.raw ((sn_steps sn red).inv q.property)
    let z := go j (by rw [Job.raw_term]; exact before_step red q.property)
    ⟨z.val,(red.tail q.property).trans (by simpa only [j,Job.raw_term] using z.property.1),z.property.2⟩

def readTerm (go : Reader r parent) (p : SN r parent) : (x : Term) →
    Steps r parent x → Result r parent
  | var i, s => ⟨_,s,fun _ => no_var_step i⟩
  | node _ es, s => complete go p s (readEdges go es (fun _ h =>
    ⟨child_sn (sn_steps p s) h,before_child s h⟩))

def readValue (go : Reader r parent) (p : SN r parent) (v : Value)
    (s : Steps r parent v.term) : Result r parent :=
  readTerm go p v.term s

def normalize (j : Job r) : Result r j.term :=
  let v := evaluate j
  readValue (fun k _ => normalize k) j.normal v.value v.steps
termination_by j
decreasing_by assumption

end Tautic.Kernel.Machine
