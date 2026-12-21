import ParenCrack
/-!
First surviving references at a crossing. The final component
either continues past x or consists just of x. In the latter case
there is a later reference and x is an early witness.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat}

theorem Early.exists_at (bp : 0 < b) (ht : Q.p b 1 = P.p (p+1) 1)
    (lo : Q.p b 1 < b) (clear : ∀ r, 1 < r → Q.p b r = 0)
    (use : ∃ i, p+1 < i ∧ i ≤ P.n ∧ P.p i 1 = b) :
    ∃ g, p+g ≤ P.n ∧ Early Q P b p g := by
  obtain ⟨i,hp,hq,e⟩ := use
  let f := fun i => decide (p < i ∧ P.p i 1 = b)
  let j := BM.first f P.n
  have ne : j ≠ 0 := ((BM.first.spec f P.n).2.2 _ (by omega) hq
    (decide_eq_true ⟨by omega,e⟩)).1
  have hit : p < j ∧ P.p j 1 = b := of_decide_eq_true (BM.first.hit ne)
  have le : j ≤ P.n := BM.first.le _ _
  have gt : p+1 < j := by
    by_cases eq : j = p+1
    · rw [eq] at hit;omega
    omega
  refine ⟨j-p,by omega,bp,by omega,ht,lo,clear,?_,by rw [Nat.add_sub_of_le (by omega : p ≤ j)];exact hit.2⟩
  intro k hk hk' y
  exact BM.first.earlier (f := f) (by omega) (by omega : k < j) (decide_eq_true ⟨hk,y⟩)

namespace Crack

theorem singleton (w : Crack P x j b) (z : Segment P b x p x) :
    p+1=x := by
  have le := z.left.base
  have gt := z.gt
  have a := w.firstCut.1
  have h := w.left
  by_cases ee : p+1 < x
  · have := z.twig.last ee;omega
  omega

theorem after (w : Crack P x j b) (e : b < x) (z : Segment P b x p x) :
    ∃ i, x < i ∧ i ≤ P.n ∧ P.p i 1 = b := by
  have lo := w.left
  obtain ⟨jb,_,v⟩ := w.firstCut
  apply Classical.byContradiction
  intro n
  apply w.noWall (by omega : b ≤ x-1) (by omega)
  refine ⟨by omega,by have := w.le;omega,?_⟩
  intro i hi hu hp
  by_cases eq : i = x
  · rw [eq];exact lo
  have := z.right.edge (by omega : x < i) hu (by omega)
  have lt : P.p i 1 ≠ b := fun y => n ⟨i,by omega,hu,y⟩
  exact v.edge (by omega) hu (by omega)

theorem raise (w : Crack P x j b) (e : b < x) (z : Segment P b x p l)
    (cap : P.Capped b 1 p) :
    Aimed P (P.aim b 1 (P.p x 1) p) b 1 (P.p x 1) p := by
  have h := w.firstCut.1
  have u := w.left
  exact (z.left.detached w.mp cap).aimed w.mp (w.root e).1 (by omega)
    (by omega) w.hh (.base P (by omega)) (w.root e).2

theorem raisedRank [R : Rank h] (w : Crack P x j b) (e : b < x)
    (z : Segment P b x p l) (d : Aimed P Q b 1 (P.p x 1) p) : P ≈ʳ Q := by
  have px := z.gt
  refine ⟨d.lower (w.before px),?_⟩
  rcases Nat.eq_or_lt_of_le z.le with eq|lt
  · subst l
    have hi := w.singleton z
    obtain ⟨g,hg,h⟩ := Early.exists_at d.up.pos (by rw [hi,d.toU] : Q.p b 1 = P.p (p+1) 1)
      (Q.lt d.up.pos _) d.clear (by rw [hi];exact w.after e z)
    exact early_bound (h.joint d.flip d.mq d.mp hg).guarded
  apply d.upper (Stored.span z.twig w.mp (by omega : p ≤ x) lt)
  · intro r hr;rw [show r=0 by omega,w.len];exact .base _ (Nat.le_of_lt e)
  rw [w.len,← P.take_p (Nat.le_refl x) 1]
  exact .one _ _ _

end Crack
end BM.Table
