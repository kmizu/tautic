import Tautic.KernelGuardMove

namespace Tautic.Kernel.Reduce
open Term
variable {r : Rules} {t u v : Term} {xs : Terms} {es ds : Edges}

variable {ps params fs : Terms} {f name : String} {m b : Term} {bs : List Branch}

theorem zip (bs : List Branch) : (bs.map Prod.fst).zip (bs.map Prod.snd) = bs := by
  induction bs <;> simp_all

theorem proj (xs : Terms) : (xs.map plain).map Prod.snd = xs := by
  induction xs <;> simp_all

theorem cut (ps : Terms) (es : Edges) :
    (ps.map plain ++ es).take ps.length = ps.map plain ∧
    (ps.map plain ++ es).drop ps.length = es := by
  induction ps <;> simp_all

theorem iota_ok (h : r.parameters f = some params.length)
    (hit : bs.find? (fun q => q.1 == name) = some (name,fs.length,b)) :
    (contract r (casesOn f ps m (apps (ctor f name) (params ++ fs)) bs)).isSome := by
  rw [casesOn,contract,eliminate,List.append_assoc]
  simp only [(cut ps _).2,List.cons_append,List.nil_append,Option.bind_eq_bind,Option.bind_some,
    peel,List.append_nil,ctor,spine,zip,h,List.take_left,List.drop_left]
  split
  · split
    · rename_i e; rw [hit] at e; contradiction
    · rename_i e; rw [hit] at e; cases e
      simp only [beq_self_eq_true,Bool.and_self,dif_pos True.intro]
      unfold transport
      split
      · rfl
      · rename_i bad; exfalso; apply bad
        simp only [casesOn,List.append_assoc,(cut ps _).1,proj]
        rw [beq_iff_eq,List.take_append_drop]; rfl
  · simp_all

end Tautic.Kernel.Reduce
