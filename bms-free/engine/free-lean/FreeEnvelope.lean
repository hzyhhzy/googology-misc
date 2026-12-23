import FreeCeiling
import ParenVerified
/-! A partial normalizer requiring only the raw backwards table.
The two endpoints are optimal even when the comparisons are allowed
to skip columns with arbitrary strictly increasing address maps. -/
namespace BM.Table.Free
set_option autoImplicit false
variable {h : Nat} {P Q A B C : Table h} {f g : Nat → Nat}

def tryEnvelope (P : Table h) : Option (Table h) :=
  let L := Parents.normalize (floor P) (floor_marked P)
  let R := Parents.normalize (ceiling P) (ceiling_marked P)
  if L = R then some L else none

theorem tryEnvelope_correct (e : tryEnvelope P = some B) :
    B.Standard ∧ rho B = rho P ∧ B.n ≤ 2^((P.n-1)*max 1 h) ∧
      ∀ S : Table h, S.Standard → rho S = rho P → S = B := by
  unfold tryEnvelope at e
  dsimp only at e
  split at e
  · rename_i v
    cases e
    obtain ⟨s,x,_,_,w,u⟩ := Parents.normalize_correct (floor_marked P)
    have y := (Parents.normalize_correct (ceiling_marked P)).2.1
    have ac : rho (floor P) = rho (ceiling P) := x.symm.trans ((congrArg rho v).trans y)
    have a : rho (floor P) ≤ rho P := not_lt.mp (floor_rank P)
    have b : rho P ≤ rho (ceiling P) := not_lt.mp (ceiling_rank P)
    have ap := le_antisymm a (b.trans_eq ac.symm)
    exact ⟨s,x.trans ap,w,fun S t k => u S t (k.trans ap.symm)⟩
  contradiction

theorem tryEnvelope_complete (a : Emb A P f) (c : Emb P C g)
    (ma : A.Marked) (mc : C.Marked) (eq : rho A = rho C) :
    tryEnvelope P = some (Parents.normalize A ma) := by
  have l : rho A ≤ rho (floor P) := not_lt.mp (floor_best a ma)
  have r : rho (ceiling P) ≤ rho C := not_lt.mp (ceiling_best c mc)
  have b : rho (floor P) ≤ rho P := not_lt.mp (floor_rank P)
  have d : rho P ≤ rho (ceiling P) := not_lt.mp (ceiling_rank P)
  have x : rho (floor P) = rho A := le_antisymm ((b.trans d).trans (r.trans_eq eq.symm)) l
  have y : rho (ceiling P) = rho A := le_antisymm (r.trans_eq eq.symm) (l.trans (b.trans d))
  have u := (Parents.normalize_correct ma).2.2.2.2.2
  have v := Parents.normalize_correct (floor_marked P)
  have w := Parents.normalize_correct (ceiling_marked P)
  unfold tryEnvelope
  dsimp only
  rw [u _ v.1 (v.2.1.trans x),u _ w.1 (w.2.1.trans y),if_pos rfl]

theorem tryEnvelope_iff : (tryEnvelope P).isSome = true ↔
    ∃ (A C : Table h) (f g : Nat → Nat),
      Emb A P f ∧ Emb P C g ∧ A.Marked ∧ C.Marked ∧ rho A = rho C := by
  constructor
  · intro e
    unfold tryEnvelope at e
    dsimp only at e
    split at e
    · rename_i v
      have x := (Parents.normalize_correct (floor_marked P)).2.1
      have y := (Parents.normalize_correct (ceiling_marked P)).2.1
      exact ⟨_,_,_,_, floor_emb P,ceiling_emb P, floor_marked _,ceiling_marked _,
        x.symm.trans ((congrArg rho v).trans y)⟩
    contradiction
  rintro ⟨A,C,f,g,a,c,ma,mc,t⟩
  rw [tryEnvelope_complete a c ma mc t]
  rfl

end BM.Table.Free

#print axioms BM.Table.Free.tryEnvelope_correct
#print axioms BM.Table.Free.tryEnvelope_iff
