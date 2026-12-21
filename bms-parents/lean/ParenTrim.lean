import ParenSeriesRank
/-!
After trimming complete copies, the remaining prefix is a
shorter sequence of copies of the same tree.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

theorem Slot.over (d : Slot P U a h p q) (e : Slot P V a h (p+t) v) :
    Slot U V a h (q+t) v := by
  have c := d.hinge.over e.hinge
  exact ⟨c.left,c.right,c.le,c.ge,c.len,fun m => (d.fixed m).symm.trans (e.fixed m),c.tail⟩

theorem Slot.shift (d : Slot X Y a h (a+j) a) (hi : a < i) (hu : i ≤ Y.n) (hr : 0 < r) :
    X.p (i+j) r = move (a+1) j (Y.p i r) := by
  have h := d.off hi hu hr
  rwa [Nat.add_sub_cancel_left] at h

theorem Series.trim (w : Series X A Y a m (k+l)) (d : Slot X Z a h (a+k*m) a) :
    Series Z A Y a m l := by
  have c := w.cut
  rw [Nat.add_mul,←Nat.add_assoc] at c
  refine ⟨⟨w.strip.width,?_⟩,d.over c⟩
  intro j hj
  have e := w.strip.copy (by omega : k+j<k+l)
  rw [Nat.add_assoc k j,Nat.add_mul,Nat.add_mul k j,←Nat.add_assoc,←Nat.add_assoc a] at e
  have q := (d.keep ((j+1)*m)).over e
  exact q

theorem Strip.agree (w : Strip X A a m k) (v : Strip Z A a m l)
    (i : Nat) (hi : i ≤ k) (hj : i ≤ l) (pos : 0 < i) :
    X.take (a+i*m) = Z.take (a+i*m) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have q := (w.copy hi).trans (v.copy hj).flip
    have e : X.take (a+i*m)=Z.take (a+i*m) := by
      by_cases hz : i=0
      · have c := q.common
        rw [take_take,take_take,Nat.min_eq_right (Nat.le_add_right _ _)] at c
        simpa [hz] using c
      exact ih (by omega) (by omega) (by omega)
    apply Table.ext (by have := q.size;omega)
    intro u _ hu r hr _
    rw [take_n] at hu
    by_cases h : u ≤ a+i*m
    · rw [X.take_p (by omega : u ≤ a+(i+1)*m),Z.take_p (by omega : u ≤ a+(i+1)*m)]
      exact common_initial e h _
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a+i*m ≤ u)
    have v := q.tail (by omega : 0 < t) (by
      have s := q.size;rw [take_n,take_n] at s;rw [take_n];omega) r hr
    rcases v with f|⟨_,_,l1,l2⟩
    · exact f.1
    exact l1.trans l2.symm

end BM.Table
