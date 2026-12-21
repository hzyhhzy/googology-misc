import ParenMarkedLoop
import ParenRank
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Parents

/-- Total normalization for backwards pointers on the previous row's path.
A standard input can bypass the preparation pass. -/
def normalize (P : Table h) (m : P.Marked) : Table h :=
  if P.standardB then P
  else markedLoop (rankExists h) P.seed.n P.seed m.seed_state

theorem normalized (m : P.Marked) :
    Normal P (normalize P m) ∧ (normalize P m).n≤2^(P.seed.n-1) := by
  unfold normalize
  split
  · rename_i s
    exact ⟨⟨standardB_iff.mp s,.refl _⟩,Nat.le_trans (by rw [m.seed_spec.2.2.1];omega)
      m.seed_state.width⟩
  obtain ⟨v,l⟩ := markedLoop_correct (rankExists h) m.seed_state
  exact ⟨⟨v.std,m.seed_spec.2.1.trans v.eq⟩,l⟩

theorem normalize_correct (m : P.Marked) :
    let Q := normalize P m
    Q.Standard ∧ rho Q = rho P ∧ Q.Ordinary ∧
    Q.n≤2^(P.seed.n-1) ∧ Q.n≤2^((P.n-1)*max 1 h) ∧
    (∀ S : Table h, S.Standard → rho S = rho P → S = Q) := by
  obtain ⟨w,l⟩ := normalized m
  refine ⟨w.std,(equal_iff_rho.mp w.eq).symm,w.ordinary,l,Nat.le_trans l ?_,
    fun _ st same => (w.unique ⟨st,equal_iff_rho.mpr same.symm⟩).symm⟩
  apply Nat.pow_le_pow_right (by omega)
  rcases Nat.eq_zero_or_pos h with e|u
  · have := m.seed_size.1
    subst h
    simp only [Nat.zero_sub,Nat.mul_zero,Nat.add_zero,Nat.max_zero,Nat.mul_one] at this ⊢
    omega
  rw [Nat.max_eq_right u]
  exact m.seed_size.2 u

theorem normalize_fixed (m : P.Marked) : normalize P m=P ↔ P.Standard :=
  ⟨fun e => e ▸ (normalized m).1.std,fun s => ((normalized m).1.same s).symm⟩

theorem normalize_ordinary (o : P.Ordinary) (method : Method) :
    normalize P o.marked=P.normalize o method :=
  (normalized o.marked).1.unique (normalizeWith_correct (rankExists h) o method)

end Parents

end BM.Table
