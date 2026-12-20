import BMRisingEnd
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}

namespace Rising



theorem interior_leaf (w : Rising P Q X Z C G d a s p q e f g r i y z k) (leaf : Leaf P z)
    (lt : y < (Z.quotient G d).n) : Leaf Q y := by
  have larger : G.root < y := by
    rcases Nat.eq_or_lt_of_le w.newLo with eq|h
    · subst y
      rw [w.source.interior lt] at leaf
      exact False.elim (leaf (by have := w.width;omega) w.beginX.le
        (w.trailTo.pre w.beginX (Nat.le_refl _)))
    exact h
  exact w.copy_leaf w.hs larger w.newHi (fun h => w.source.interior h ▸ leaf)

theorem covered (w : Rising P Q X Z C G d a s p q e f g r i y z k) (leaf : Leaf P z) (c : Covered P f r i z) :
    Protected Q g r i y := by
  obtain ⟨zero,j,lo,up,en⟩ := c
  have hz : Q.p y (r+1) = 0 := by rw [←w.source.copy w.fromRow];exact zero
  have region : ∃ m, i ≤ m ∧ m ≤ Q.p y r ∧ m ≤ a ∧ g m = (Z.quotient G d).n := by
    by_cases g : G.root ≤ Q.p y r
    · exact ⟨G.root,w.early,g,Nat.le_of_eq (w.large w.hs).1.symm,w.atHead w.hs⟩
    rw [w.source.copy (w.exactRow hz (by omega))] at up
    have hi := w.pair.pos
    have hj : j ≤ a := by rw [(w.large w.hs).1];omega
    have old := w.xend (by omega : 0 < j) (by omega) (by have := w.source.lower;omega) en
    exact ⟨j,lo,up,hj,(w.holds (by omega) hj old).2.2⟩
  obtain ⟨m,hm,hp,ha,eq⟩ := region
  have hv := w.newHi
  refine ⟨?_,.inr (.inr ⟨hz,m,hm,hp,by omega⟩)⟩
  rcases Nat.eq_or_lt_of_le hv with e'|lt
  · have hi := w.pair.pos
    have d := (w.ready (by omega : 0 < m) ha).1
    rw [eq,←e'] at d
    exact d.leaf (Nat.lt_of_le_of_lt hp (Q.lt (by have := w.pair.lt;omega) _))
  exact w.interior_leaf leaf lt

theorem secured (w : Rising P Q X Z C G d a s p q e f g r i y z k) : Protected Q g r i y := by
  rcases Nat.eq_or_lt_of_le (Nat.le_trans w.early w.source.lower) with eq|lt
  · exact w.sameEnd eq.symm
  have z := w.protected_old lt
  rcases z.2 with t|⟨eq,lead⟩|c
  · exact w.terminal t
  · exact w.finish lt eq lead
  exact w.covered z.1 c

end Rising
end BM.Table
