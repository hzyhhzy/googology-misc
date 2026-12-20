import BMFixedPair
/-! A protected pair may straddle the rewritten segment. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


namespace Update

theorem outer_covered (w : Update P Q X Z C G d a s p q e f g)
    (hu : 0 < u) (hv : q+u ≤ Q.n) (hr : 0 < r) (hi : 0 < i) (ha : i ≤ a)
    (c : Covered P f r i (p+u)) : Covered Q g r i (q+u) := by
  obtain ⟨zero,k,lo,up,en⟩ := c
  have h1 := w.slot.right
  have h2 := w.slot.left
  have n := w.slot.size
  rcases Nat.lt_or_ge p k with big|small
  · exact w.slot.covered w.tailEnd hu hv hr zero big (by omega) up en
  have he : k ≤ a := by
    by_cases b : a < k
    · have z := w.oldBook.node (by omega : 0 < k) (by have := w.slot.le;omega)
      exact False.elim (w.slot.closed (by omega : p < p+u) (by omega) b small (by omega)
        (z.region.prior w.original (by omega) en))
    omega
  obtain ⟨_,ex,_,eq⟩ := w.out (by omega : 0 < k) he (by omega) en
  obtain ⟨_,ec,_⟩ := w.holds (by omega : 0 < k) he (by omega)
  have target : Link a s p q 0 k k := .fixed (.of_le he (Nat.zero_le _))
  refine ⟨?_,k,lo,(target.mono (w.slot.tail hu hv _ hr) h2 h1).mp up,by omega⟩
  have h := (w.slot.tail hu hv (r+1) (by omega)).pos
  rw [zero] at h;omega

theorem outer_safe (w : Update P Q X Z C G d a s p q e f g)
    (ha : i ≤ a) (hu : 0 < u) (hr : 0 < r) (he : r+1 < e i)
    (pair : Pair Q r i (q+u)) : Protected Q g r i (q+u) := by
  have hi := pair.pos
  have ok := w.permitted ha pair.row he
  have old := w.slot.outer_pair hu hr ok pair
  have d := (w.entry hi ha).safe hr he old
  refine ⟨w.slot.leaf hu d.1,?_⟩
  rcases d.2 with t|⟨eq,lead⟩|c
  · exact .inl (w.slot.terminal hu pair.le (.fixed (ok.lower (by omega))) t)
  · obtain ⟨_,ex,lt,en⟩ := w.out hi ha (by omega : p < p+u) (Nat.le_of_eq eq.symm)
    have ec := (w.holds hi ha (by omega)).2.1
    exact .inr (.inl ⟨by omega,w.slot.outer_lead hu pair.le
      (fun _ _ => w.frame lt _) hi ha lead⟩)
  exact .inr (.inr (w.outer_covered hu pair.le hr hi ha c))

theorem outer_cap (w : Update P Q X Z C G d a s p q e f g)
    (hi : 0 < i) (ha : i ≤ a) (hu : 0 < u) (hv : q+u ≤ Q.n) (ht : g i < q+u)
    (hr : e i < r) : Q.p (q+u) r ≠ i := by
  intro eq
  have n := w.slot.size
  have link := w.slot.tail hu hv r (by omega)
  rw [eq] at link
  have bound : f i < p+u := by
    by_cases late : p+u ≤ f i
    · obtain ⟨_,ex,_,en⟩ := w.out hi ha (by omega) late
      have ec := (w.holds hi ha (by omega)).2.1
      omega
    omega
  exact (w.entry hi ha).cap bound (by omega) hr
    (link.symm.same (Nat.le_trans ha w.slot.right)).1.symm

end Update
end BM.Table
