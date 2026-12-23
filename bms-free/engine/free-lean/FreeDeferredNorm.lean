import FreeDeferredCheck
import FreeEnvelope
/-! A verified normalizer for two-sided bounds with a delayed lower endpoint.
No evidence of well-formedness of the lower table is required as input. -/
namespace BM.Table.Free
open Deferred
set_option autoImplicit false
variable {h : Nat} {A B P : Table h} {f : Nat → Nat}

def trySource (P A : Table h) (f : Nat → Nat) : Option (Table h) :=
  if m : A.Marked ∧ accepts A P f then
    let L := Parents.normalize A m.1
    let R := Parents.normalize (ceiling P) (ceiling_marked P)
    if L = R then some R else none
  else none

theorem trySource_correct (e : trySource P A f = some B) :
    B.Standard ∧ rho B = rho P ∧ B.n ≤ 2^((P.n-1)*max 1 h) ∧
      ∀ S : Table h, S.Standard → rho S = rho P → S = B := by
  unfold trySource at e
  split at e
  · rename_i m
    dsimp only at e
    split at e
    · rename_i v
      cases e
      obtain ⟨s,y,_,_,w,u⟩ := Parents.normalize_correct (ceiling_marked P)
      have x := (Parents.normalize_correct m.1).2.1
      have eq : rho A = rho (ceiling P) := x.symm.trans ((congrArg rho v).trans y)
      have a : rho A ≤ rho P := not_lt.mp ((accepts_iff.mp m.2).rank m.1)
      have b : rho P ≤ rho (ceiling P) := not_lt.mp (ceiling_rank P)
      have cp : rho (ceiling P) = rho P := le_antisymm (eq.symm.trans_le a) b
      exact ⟨s,y.trans cp,by rw [ceiling_n] at w; exact w,fun S t k => u S t (k.trans cp.symm)⟩
    contradiction
  contradiction

/-- First try the least marked upper bound itself as a delayed lower bound.
The original, undelayed two-sided algorithm is the fallback. -/
def tryDeferred (P : Table h) : Option (Table h) :=
  if accepts (ceiling P) P id then
    some (Parents.normalize (ceiling P) (ceiling_marked P))
  else tryEnvelope P

theorem tryDeferred_correct (e : tryDeferred P = some B) :
    B.Standard ∧ rho B = rho P ∧ B.n ≤ 2^((P.n-1)*max 1 h) ∧
      ∀ S : Table h, S.Standard → rho S = rho P → S = B := by
  unfold tryDeferred at e
  split at e
  · rename_i m
    apply trySource_correct (A:=ceiling P) (f:=id)
    unfold trySource
    rw [dif_pos (And.intro (ceiling_marked P) m)]
    dsimp only
    rw [if_pos rfl]
    exact e
  exact tryEnvelope_correct e

end BM.Table.Free

#print axioms BM.Table.Free.trySource_correct
#print axioms BM.Table.Free.tryDeferred_correct
