import Tautic.KernelGradeRead

namespace Tautic.Dependent.Link.Inductive.Graded
open Kernel Kernel.Term Kernel.Native Kernel.Stage Kernel.Positive
open Kernel.Sized (Size layer layer_data layer_le layer_project Subset)

variable {r : Rules} {ds : List Description} {D : Description} {P : Run r ds D}
  {U : Bound r (D.spec P.base)} {t x y m : Term} {a b : Ty} {s : Size}
  {xs : Terms} {as : List Ty} {σ : Kernel.Sub} {Γ : List Ty}
variable {fs : List Fn} {f : Fn} {i n : Nat}
open Source
variable {C L : Context} {k : Nat}

variable {M : Interpretation r} {reg : Registry} {δ : String → Option Term}
  {str : StrOp → List Input → Option Output} {zs : Terms} {us : List Family}

def attachOne (reg : Registry) (n : Nat) (ds : List Description) (C : Context)
    (t : Term) (D : Description) : Option Context := do
  if reg.params D.name == some D.arity then
    let e ← certify ds D C n t
    provide n C t e.type e.sig
  else none

def choose (reg : Registry) (n : Nat) (ds : List Description) (C : Context)
    (t : Term) : List Description → Option Context
  | [] => none
  | D::es => attachOne reg n ds C t D <|> choose reg n ds C t es

def install (reg : Registry) (n : Nat) (ds : List Description) :
    Context → Terms → Option Context
  | C, [] => some C
  | C, t::ts => do
    let G ← choose reg n ds C t ds
    install reg n ds G ts

theorem one_sound {M : Interpretation (reg.rules δ str)} (ok : Stable (reg.rules δ str))
    (lib : Stock M ds) (h : ValidCtx _ M C) (m : D ∈ ds)
    (p : attachOne reg n ds C t D = some L) : ValidCtx _ M L ∧ SN (reg.rules δ str) t := by
  unfold attachOne at p
  split at p
  · rename_i ar
    obtain ⟨e,_,a⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨B,b⟩ := lib.2.2 _ m
    let P : Run (reg.rules δ str) ds D :=
      ⟨M,B,lib,b,ok,eq_of_beq ar,fun u v => simple_sn ok u v⟩
    have z := provided ok h (e.valid P h) a
    exact ⟨z.1,z.2.1⟩
  · contradiction

theorem choose_sound {es} {M : Interpretation (reg.rules δ str)} (ok : Stable (reg.rules δ str))
    (lib : Stock M ds) (h : ValidCtx _ M C) (sub : es ⊆ ds)
    (p : choose reg n ds C t es = some L) : ValidCtx _ M L ∧ SN (reg.rules δ str) t := by
  induction es with
  | nil => contradiction
  | cons D es ih =>
    cases v : attachOne reg n ds C t D with
    | none =>
      apply ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simpa [choose,v] using p
    | some G =>
      have q : G = L := by simpa [choose,v] using p
      subst G
      exact one_sound ok lib h (sub (by simp)) v

theorem install_sound {M : Interpretation (reg.rules δ str)} (ok : Stable (reg.rules δ str))
    (lib : Stock M ds) (h : ValidCtx _ M C)
    (p : install reg n ds C zs = some L) :
    ValidCtx _ M L ∧ ∀ t ∈ zs, SN (reg.rules δ str) t := by
  induction zs generalizing C with
  | nil => cases p; exact ⟨h,by simp⟩
  | cons z zs ih =>
    obtain ⟨G,g,u⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨b,x⟩ := choose_sound ok lib h (fun _ i => i) g
    obtain ⟨w,y⟩ := ih b u
    exact ⟨w,List.forall_mem_cons.mpr ⟨x,y⟩⟩

def registry (us : List Family) : Registry :=
  ⟨fun f => us.find? (fun F => F.name == f) <|>
    if f == "False" then some ⟨"False",[],[],.prop,[],true⟩ else none,none⟩

def prepareAll (n : Nat) (us : List Family) (zs : Terms) : Option Context := do
  let (C,ds) ← catalogue n 2 scalars [] us
  install (registry us) n ds C zs

theorem prepared (ok : Stable ((registry us).rules δ str))
    (p : prepareAll n us zs = some L) :
    let r := (registry us).rules δ str
    Certified r L.toHeader ∧ (∀ F ∈ us, Safe r F) ∧ ∀ z ∈ zs, SN r z := by
  obtain ⟨⟨G,ds⟩,a,b⟩ := Option.bind_eq_some_iff.mp p
  have base := import_scalar (import_scalar
    (init (fun _ => Candidate.top ((registry us).rules δ str))) (id := 0) (.inl rfl)) (id := 1) (.inr rfl)
  obtain ⟨⟨N,h,m⟩,s⟩ := catalogue_sound ok base (Nat.le_refl 2) ⟨rfl,rfl,by simp⟩ a
  obtain ⟨q,k⟩ := install_sound ok m h b
  exact ⟨q.certified,s,k⟩

end Tautic.Dependent.Link.Inductive.Graded
