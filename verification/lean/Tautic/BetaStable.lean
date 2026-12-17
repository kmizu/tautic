import Tautic.BetaDecision

namespace Tautic.Dependent.Beta
open Tm
open Quasi (Full Formed Valid)
open Kernel.Embed (raw)

variable {Γ : Ctx} {a b c d f t u v x y : Tm} {i j : SortK}

open NbE


variable {n m : Nat} {e : Env} {z : Val}

theorem eval_more {q} (h : eval n e t = some q) (l : n ≤ m) : eval m e t = some q := by
  induction n generalizing m e t with
  | zero => simp [eval] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have le : n ≤ m := by omega
      cases t with
      | var | sort => exact h
      | pi a b | lam a b =>
        cases p : eval n e a with
        | none => simp [eval,p] at h
        | some k => simpa [eval,p,ih p le] using h
      | app f x =>
        cases p : eval n e f with
        | none => simp [eval,p] at h
        | some k =>
          cases d : eval n e x with
          | none => simp [eval,p,d] at h
          | some w =>
            have i := ih p le
            have j := ih d le
            obtain ⟨y,hy⟩ := k
            cases y with
            | fn a b δ =>
              cases r : eval n (push w.val δ) b with
              | none => simp [eval,p,d,r] at h
              | some v => simpa [eval,p,d,r,i,j,ih r le] using h
            | prod | «universe» => simp [eval,p,d] at h
            | _ => simpa [eval,p,d,i,j] using h

theorem reify_more {q} (h : reify n z = some q) (l : n ≤ m) : reify m z = some q := by
  induction n generalizing m z with
  | zero => simp [reify] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have le : n ≤ m := by omega
      cases z with
      | «universe» | free => exact h
      | spine f x =>
        cases p : reify n f with
        | none => simp [reify,p] at h
        | some v =>
          cases d : reify n x with
          | none => simp [reify,p,d] at h
          | some w => simpa [reify,p,d,ih p le,ih d le] using h
      | prod a b e | fn a b e =>
        cases p : reify n a with
        | none => simp [reify,p] at h
        | some v =>
          cases d : eval n (fresh e) b with
          | none => simp [reify,p,d] at h
          | some w =>
            cases k : reify n w.val with
            | none => simp [reify,p,d,k] at h
            | some y => simpa [reify,p,d,k,ih p le,eval_more d le,ih k le] using h

theorem normalize_more (h : (normalize n t).map Subtype.val = some x) (l : n ≤ m) :
    (normalize m t).map Subtype.val = some x := by
  cases p : eval n Val.free t with
  | none => simp [normalize,p] at h
  | some v =>
    cases q : reify n v.val with
    | none => simp [normalize,p,q] at h
    | some u => simpa [normalize,p,q,eval_more p l,reify_more q l] using h

end Tautic.Dependent.Beta
