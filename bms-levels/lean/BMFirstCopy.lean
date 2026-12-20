import BMNewCap
/-! Each new first-row edge has an old ancestor path behind it, even if
a virtual last column has moved up to a more distant parent. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


namespace Edit

theorem first_copy (w : Edit P Q X Z C G d a s p q)
    (hy : G.root < y) (hy' : y ≤ (Z.quotient G d).n) :
    G.root ≤ Q.p y 1 ∧ Chain P 1 (y+d*G.w) (Q.p y 1+d*G.w) := by
  have path := w.z.returns.pre w.fresh (Nat.le_refl _)
  have low := w.result.inside w.fresh.le path hy hy'
  have cp := w.source_edge hy hy' (by omega : 0 < 1) (by omega)
  rw [move_ge low] at cp
  have len := w.width
  refine ⟨low,?_⟩
  rcases Nat.eq_or_lt_of_le hy' with eq|lt
  · subst y
    rw [len,←w.via.size] at cp
    rw [len,←cp]
    exact ((Chain.step (w.via.first w.active.npos)).pre w.beginX (Nat.le_refl _))
  apply Chain.step
  rw [w.prior_edge (by omega : y+d*G.w < X.n),cp]
  exact .refl _

theorem copy_leaf (w : Edit P Q X Z C G d a s p q) (hs : 1 < G.top)
    (hy : G.root < y) (hy' : y ≤ (Z.quotient G d).n)
    (old : y < (Z.quotient G d).n → Leaf P (y+d*G.w)) : Leaf Q y := by
  rcases Nat.eq_or_lt_of_le hy' with eq|lt
  · subst y;exact (w.root_region hs).leaf hy
  apply w.result.leaf
  intro _
  have c := (w.first_copy (by omega : G.root < y+1) lt).2
  have l := (c.next (by have := Q.lt (by omega : 0 < y+1) 1;omega)).le
  rw [show y+1+d*G.w=y+d*G.w+1 by omega] at l
  have := (old lt).next (by have := w.width;have := w.beginX.le;omega)
  omega

theorem inner_path (w : Edit P Q X Z C G d a s p q) (hs : 1 < G.top)
    (hx : p < x) (hu : x ≤ X.n) :
    Chain P 1 x (P.childStart X G) ∧ P.childStart X G ≤ G.root+d*G.w := by
  obtain ⟨_,_,ep,_,ref⟩ := w.large hs
  have c := ref.cut
  have lo : P.childStart X G ≤ x := by
    rw [ep,retain] at hx
    split at hx <;> omega
  exact ⟨w.original.forest w.beginX.le c.path lo hu,w.b_le_v hs⟩

end Edit
end BM.Table
