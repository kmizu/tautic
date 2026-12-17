import Tautic.KernelJoinScalar

namespace Tautic.Kernel.Join
open Term Positive

variable {r : Rules} {t u v x y z a b m f : Term} {xs ys ps fs : Terms}
  {h : Head} {k : Nat} {es cs ds : Edges} {bs : List Branch}

theorem commute_edge (p : Step r t u) (ih : ∀ v, Step r t v → Common r u v)
    (l : Edges) (q : EdgeRed r (l ++ (k,t)::es) cs) :
    ∃ ds, Parallel r (l ++ (k,u)::es) ds ∧ Parallel r cs ds := by
  induction l generalizing cs with
  | nil =>
    cases q with
    | head s =>
      obtain ⟨z,a,b⟩ := ih _ s
      exact ⟨_,.cons a (.refl _),.cons b (.refl _)⟩
    | tail s =>
      exact ⟨_,.cons .refl ((Parallel.refl _).step s),.cons (.tail .refl p) (.refl _)⟩
  | cons e l ind =>
    cases e
    cases q with
    | head s =>
      exact ⟨_,.cons (.tail .refl s) (.refl _),
        .cons .refl ((Parallel.refl _).step (.atPos l _ es p))⟩
    | tail s =>
      obtain ⟨_,a,b⟩ := ind s
      exact ⟨_,.cons .refl a,.cons .refl b⟩

theorem local_join (c : Coherent r) (p : Step r t u) (q : Step r t v) : Common r u v := by
  induction p generalizing v with
  | root a => exact atRoot c a q
  | under h l k rs p ih =>
    rcases q.nodeInv with w | ⟨cs,rfl,e⟩
    · exact symm (atRoot c w (.under h l k rs p))
    · obtain ⟨ds,a,b⟩ := commute_edge p (fun _ => ih) l e
      exact ⟨_,Reduce.attach a h [],Reduce.attach b h []⟩

def ConfluentAt (r : Rules) (t : Term) :=
  ∀ {u v}, Steps r t u → Steps r t v → Common r u v

theorem decompose (p : Steps r t u) : t = u ∨ Plus r t u := by
  cases p with
  | refl => exact .inl rfl
  | tail h s => exact .inr (h.first s)

-- Local confluence includes overlaps of the fix rule with a prefix
-- of its own spine, and the non-linear string reflexivity rule.
theorem confluence (c : Coherent r) (sn : SN r t) : ConfluentAt r t := by
  induction sn with
  | intro t _ ih =>
    intro u v p q
    rcases decompose p with rfl | ⟨x,s,a⟩
    · exact ⟨_,q,.refl⟩
    rcases decompose q with rfl | ⟨y,h,b⟩
    · exact ⟨_,.refl,p⟩
    obtain ⟨z,g,j⟩ := local_join c s h
    obtain ⟨w,f,k⟩ := ih x s a g
    obtain ⟨l,d,e⟩ := ih y h b (j.trans k)
    exact ⟨l,f.trans e,d⟩

def Normal (r : Rules) (u : Term) := ∀ v, ¬ Step r u v

theorem stuck (h : Normal r t) (p : Steps r t u) : t = u := by
  rcases decompose p with e | ⟨_,q,_⟩
  · exact e
  · exact False.elim (h _ q)

theorem unique (c : Coherent r) (sn : SN r t) (p : Steps r t u) (q : Steps r t v)
    (a : Normal r u) (b : Normal r v) : u = v := by
  obtain ⟨z,g,h⟩ := confluence c sn p q
  exact (stuck a g).trans (stuck b h).symm

theorem strategy (c : Coherent r) (sn : SN r t) (p : Steps r t u) (a : Normal r u) :
    Reduce.normalize r t sn = u := by
  obtain ⟨q,b,_⟩ := Reduce.normal_form sn
  exact unique c sn q p b a

end Tautic.Kernel.Join
