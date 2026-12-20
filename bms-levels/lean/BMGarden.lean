import BMEnd
/-! Eligibility of the new columns and inheritance of the endpoint checks. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


theorem Region.tree (o : P.Ordinary) (hi : i ≤ P.n) : Region P i (P.treeEnd i) := by
  have c := treeEnd_path hi
  refine ⟨c.le,P.treeEnd_le i,c,?_⟩
  intro x y hx hx' hy hy' d
  have p := o.forest (P.treeEnd_le i) c (Nat.le_of_lt hy) hy'
  exact Nat.not_le_of_lt hx ((d.trans p).end_le hx')

theorem Edit.root_region (w : Edit P Q X Z C G d a s p q) (hs : 1 < G.top) :
    Region Q G.root (Z.quotient G d).n := by
  obtain ⟨ha,_,_,hq,_⟩ := w.large hs
  apply w.result.region w.fresh.le (w.z.returns.pre w.fresh (Nat.le_refl _))
  rw [←hq,←ha]
  exact w.slot.flip.detached.start

theorem Edit.new_screen (w : Edit P Q X Z C G d a s p q) (hs : 1 < G.top)
    (hi : G.root ≤ i) : Screen Q i (Z.quotient G d).n := by
  intro hv
  obtain ⟨_,_,_,_,ref⟩ := w.large hs
  have body : G.root+d*G.w < C.n := by have := w.width;have := w.n;omega
  have f := w.z.qfit (Nat.le_refl _) (ref.choose body).fits
  exact w.z.screen w.fresh (f.mono hi) hv

namespace Update

theorem ready (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i) (ha : i ≤ a) :
    Region Q i (g i) ∧ Screen Q i (g i) := by
  rcases Nat.eq_or_lt_of_le (Nat.le_trans ha w.span.2.1) with eq|lt
  · subst i
    have hs : 1 < G.top := by
      rcases w.kind with ⟨_,ea,_⟩|⟨hs,_⟩
      · omega
      exact hs
    rw [w.atHead hs]
    exact ⟨w.root_region hs,w.new_screen hs (Nat.le_refl _)⟩
  rcases Nat.lt_or_ge (f i) X.n with early|late
  · have reg := w.early_region hi lt early
    have h1 : g i < (Z.quotient G d).n := by
      rw [w.frontEnd lt,if_neg (Nat.ne_of_lt early)];have := w.z.extent.1;omega
    exact ⟨reg,.before reg hi (w.standard_before h1)⟩
  have z := w.entry hi ha
  have fit := (z.force w.toPivot (Nat.le_of_lt lt) late).2
  obtain ⟨eq,_,en⟩ := w.holds hi ha late
  refine ⟨w.held_region hi ha late,?_⟩
  rw [en]
  exact w.z.screen w.fresh (w.z.qfit (Nat.le_of_lt lt) (by rw [eq];exact fit))

theorem middle (w : Update P Q X Z C G d a s p q e f g) (ha : a < i) (hq : i ≤ q) :
    Node Q (newRow a p q e) g i := by
  have hs : 1 < G.top := by
    rcases w.kind with ⟨_,_,_,_,eq,_⟩|⟨h,_⟩
    · omega
    exact h
  obtain ⟨ea,_,_,eq,_⟩ := w.large hs
  have hi : G.root < i := by omega
  have hv := w.fresh.le
  have reg : Region Q i (g i) := by
    rw [w.garden hi hq];exact .tree w.result (by omega)
  have row : newRow a p q e i = 2 := by rw [newRow,if_neg (by omega),if_pos hq]
  have endi : g i ≤ (Z.quotient G d).n := by
    rw [w.garden hi hq];exact (w.root_region hs).ends hi (by omega)
  refine ⟨by omega,by omega,reg,?_,?_,fun _ _ _ _ _ => by omega⟩
  · intro y r hy hy' hr e
    have c := w.result.marked.first hy' (by omega : 0 < r)
    rw [e] at c
    have z := c.end_le hy'
    rw [w.garden hi hq] at hy;omega
  rcases Nat.eq_or_lt_of_le endi with h|h
  · rw [h];exact w.new_screen hs (Nat.le_of_lt hi)
  exact .before reg (by omega) (w.standard_before h)

theorem later (w : Update P Q X Z C G d a s p q e f g) (hq : q < i) (hi : i ≤ Q.n) :
    Node Q (newRow a p q e) g i := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hq)
  have n := w.slot.size
  apply w.slot.node w.tailEnd (by omega : 0 < t) (w.oldBook.node (by omega) (by omega))
  rw [newRow,if_neg (by have := w.slot.right;omega),if_neg (by omega),Nat.add_sub_cancel_left]

end Update
end BM.Table
