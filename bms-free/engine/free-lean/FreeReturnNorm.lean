import FreeReturnCheck
import FreeDeferredNorm
/-! Compose an arbitrary delayed comparison with a block map and the
canonical upper bound. The caller supplies no rank calculation. -/
namespace BM.Table.Free
set_option autoImplicit false
variable {h : Nat} {L A P B : Table h} {f g D : Nat → Nat}

def tryReturn (P A L : Table h) (f D g : Nat → Nat) : Option (Table h) :=
  if m : L.Marked ∧ Deferred.accepts L A g ∧ Return.accept A P f D then
    let s := Parents.normalize L m.1
    let t := Parents.normalize (ceiling P) (ceiling_marked P)
    if s = t then some t else none
  else none

theorem tryReturn_correct (e : tryReturn P A L f D g = some B) :
    B.Standard ∧ rho B = rho P ∧ B.n ≤ 2^((P.n-1)*max 1 h) ∧
      ∀ S : Table h, S.Standard → rho S = rho P → S = B := by
  unfold tryReturn at e
  split at e
  · rename_i m
    dsimp only at e
    split at e
    · rename_i same
      cases e
      obtain ⟨s,y,_,_,w,u⟩ := Parents.normalize_correct (ceiling_marked P)
      have x := (Parents.normalize_correct m.1).2.1
      have eq : rho L = rho (ceiling P) := x.symm.trans ((congrArg rho same).trans y)
      have left : rho L ≤ rho A := not_lt.mp ((Deferred.accepts_iff.mp m.2.1).rank m.1)
      have mid : rho A ≤ rho P := not_lt.mp (Return.accept.rank m.2.2)
      have right : rho P ≤ rho (ceiling P) := not_lt.mp (ceiling_rank P)
      have z : rho (ceiling P) = rho P :=
        le_antisymm (eq.symm.trans_le (left.trans mid)) right
      exact ⟨s,y.trans z,by rw [ceiling_n] at w; exact w,fun S a q => u S a (q.trans z.symm)⟩
    contradiction
  contradiction

end BM.Table.Free
#print axioms BM.Table.Free.tryReturn_correct
