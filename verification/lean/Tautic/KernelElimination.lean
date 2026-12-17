import Tautic.KernelCaseView

namespace Tautic.Kernel
open Term

variable {r : Rules} {d : DataSpec} {f : String} {ps : Terms} {s m u : Term}
    {bs cs : List Branch} {fields : Terms} {t : Term}

theorem Steps.sub (ok : Stable r) (s : Steps r t u) (σ) :
    Steps r (subst σ t) (subst σ u) := by
  induction s with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (h.sub ok σ)

theorem Hits.forward (h : Hits r f s bs fields t) (names : bs.map Prod.fst = cs.map Prod.fst)
    (p : Parallel r (bs.map Prod.snd) (cs.map Prod.snd)) :
    ∃ u, Hits r f s cs fields u ∧ Steps r t u := by
  obtain ⟨params,n,rfl,arity,found⟩ := h
  rcases parallel_find names p n with ⟨e,_⟩ | ⟨k,a,b,e,g,q⟩
  · rw [e] at found; cases found
  · rw [found] at e
    cases e
    exact ⟨_,⟨params,n,rfl,arity,g⟩,q⟩

theorem Hits.backward (h : Hits r f s cs fields u) (names : bs.map Prod.fst = cs.map Prod.fst)
    (p : Parallel r (bs.map Prod.snd) (cs.map Prod.snd)) :
    ∃ t, Hits r f s bs fields t ∧ Steps r t u := by
  obtain ⟨params,n,rfl,arity,found⟩ := h
  rcases parallel_find names p n with ⟨_,e⟩ | ⟨k,a,b,e,g,q⟩
  · rw [e] at found; cases found
  · rw [found] at g
    cases g
    exact ⟨_,⟨params,n,rfl,arity,e⟩,q⟩

theorem Candidate.node_mem (C : Candidate r) (h : Head) (es : Edges)
    (a : ∀ e ∈ es, SN r e.2)
    (b : ∀ {ds}, Parallel r es ds → Neutral r (node h ds) ∧
      ∀ {v}, Root r (node h ds) v → C.mem v) :
    C.mem (node h es) := by
  suffices ∀ ds, EdgesSN r ds → Parallel r es ds → C.mem (node h ds) from
    this es (edges_sn a) (.refl _)
  intro ds acc
  induction acc with
  | intro ds _ ih =>
    intro p
    obtain ⟨n,root⟩ := b p
    apply C.expand n
    intro y red
    rcases red.nodeInv with q | ⟨ys,rfl,q⟩
    · exact root q
    · exact ih ys q (p.step q)

def Covered (r : Rules) (d : DataSpec) (f : String) (bs : List Branch) :=
  ∀ {t}, Constructor t → d.valid t → ∃ fields b, Hits r f t bs fields b

theorem Data.eliminate (C : Candidate r) (ok : Stable r) (scrut : Data r d s)
    (params : ∀ p ∈ ps, SN r p) (motive : SN r m)
    (branches : ∀ b ∈ bs, SN r b.2.2) (cover : Covered r d f bs)
    (body : ∀ {v fields b}, Steps r s v → d.valid v → Hits r f v bs fields b →
       C.mem (subst (replace fields) b)) :
    C.mem (Kernel.casesOn f ps m s bs) := by
  apply C.node_mem _ (caseEdges ps m s bs)
  · simp only [caseEdges,List.forall_mem_append,List.forall_mem_map,List.forall_mem_cons]
    exact ⟨⟨params,motive,scrut.sn,by simp⟩,branches⟩
  intro es p
  obtain ⟨qs,n,t,cs,hl,hn,rfl,st,sub⟩ := parallel_cases p
  rw [hl,hn]
  change Neutral r (Kernel.casesOn f qs n t cs) ∧
    ∀ {v}, Root r (Kernel.casesOn f qs n t cs) v → C.mem v
  constructor
  · refine ⟨(by intro a b h; cases h),(.inl (by intro h; cases h)),
      (by simp [Kernel.casesOn,dataHead]),?_⟩
    by_cases red : ∃ u, Step r t u
    · obtain ⟨u,h⟩ := red
      right
      refine ⟨Kernel.casesOn f qs n u cs,?_⟩
      simpa [Kernel.casesOn,List.append_assoc,plain] using
        Step.under (.cases f qs.length (cs.map Prod.fst)) (qs.map plain ++ [plain n])
          0 (cs.map Prod.snd) h
    · rcases scrut.canonical st (fun h => red ⟨_,h⟩) with free | c
      · exact .inl (.blocked _ _ _ _ free)
      · obtain ⟨fields,b,g⟩ := cover c (scrut.valid st c)
        obtain ⟨v,k,_⟩ := g.forward hn sub
        exact .inr ⟨_,.root (Root.case_iff.mpr ⟨_,_,k,rfl⟩)⟩
  · intro v root
    obtain ⟨fields,b,g,rfl⟩ := Root.case_iff.mp root
    obtain ⟨a,hit,ab⟩ := g.backward hn sub
    have c : Constructor t := by
      obtain ⟨params,n,e,_⟩ := g
      exact ⟨_,_,_,e⟩
    exact C.steps (body st (scrut.valid st c) hit) (ab.sub ok _)

end Tautic.Kernel
