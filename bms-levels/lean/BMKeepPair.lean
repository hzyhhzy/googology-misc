import BMRisingCovered
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


namespace Update

theorem initial_match (w : Update P Q X Z C G d a s p q e f g) (hs : 1 < G.top)
    (hr : 0 < r) (he : r+1 < e i) (pair : Pair Q r i G.root) :
    Protected Q g r i G.root := by
  have hi := pair.lt
  by_cases still : G.root < (Z.quotient G d).n ∨ r+1 ≤ G.top
  · have old : Pair P r i G.root := by
      refine ⟨pair.row,pair.pos,hi,Nat.le_of_lt w.anchor',?_,?_⟩
      · apply pair.path.same
        intro j _ he
        rcases Nat.eq_or_lt_of_le he with e|lt
        · subst j;exact w.old_anchor (by omega)
        exact w.frame lt _
      rw [w.frame hi,w.old_anchor still,pair.eq]
    have leaf := ((w.beforeRoot pair.pos hi).safe hr he old).1
    exact False.elim (leaf w.anchor w.beginX.le (w.path hs))
  have hu := w.z.extent.1
  have hh : G.root = (Z.quotient G d).n := by omega
  have sr := w.source_front hs hh (by omega : G.top ≤ r)
  exact Rising.secured ⟨w,hs,Nat.le_of_lt hi,Nat.le_refl _,hu,hr,he,pair,sr,
    by omega,by omega⟩

theorem projected_match (w : Update P Q X Z C G d a s p q e f g) (hs : 1 < G.top)
    (ha : i ≤ G.root) (hy : G.root < y) (hy' : y ≤ (Z.quotient G d).n)
    (hr : 0 < r) (he : r+1 < e i) (pair : Pair Q r i y) : Protected Q g r i y := by
  have hi := pair.pos
  have old : Q.p y (r+1) < G.root := by
    rw [←pair.eq];exact Nat.lt_of_lt_of_le (Q.lt hi _) ha
  by_cases l : Q.p y r < G.root
  · have low := (pair.path.next (Nat.ne_of_gt pair.lt)).le
    obtain ⟨z,src⟩ := w.source_body hs hy hy' hr l (by omega)
    exact Rising.secured ⟨w,hs,ha,Nat.le_of_lt hy,hy',hr,he,pair,src,by omega,by omega⟩
  by_cases head : y = (Z.quotient G d).n ∧ Q.p y (r+1) = 0
  · refine ⟨?_,.inr (.inr ⟨head.2,G.root,ha,by omega,by rw [w.atHead hs];omega⟩)⟩
    rw [head.1];exact (w.root_region hs).leaf (by omega)
  obtain ⟨z,src⟩ := w.source_body hs hy hy' (Nat.succ_pos r) old
    (fun eq => Nat.pos_of_ne_zero (fun hx => head ⟨eq,hx⟩))
  exact Rising.secured ⟨w,hs,ha,Nat.le_of_lt hy,hy',hr,he,pair,src,by omega,by omega⟩

end Update
end BM.Table
