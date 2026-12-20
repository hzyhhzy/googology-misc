import BMGarden
/-! Matches whose later column is unchanged. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


theorem Lead.same (l : Lead P r i y) (left : ∀ t, r < t → P.p i t = Q.p j t)
    (right : ∀ t, r < t → P.p y t = Q.p z t) : Lead Q r j z := by
  intro s hs pre
  rw [←left s hs,←right s hs]
  apply l _ hs
  intro k hk hu
  rw [left _ hk,right _ hk,pre _ hk hu]

theorem Edit.still_last (w : Edit P Q X Z C G d a s p q) (hy : y < G.root)
    (last : ∀ ⦃z⦄, y < z → z ≤ P.n → ¬Chain P 1 z i) (hi : i ≤ y) :
    ∀ ⦃z⦄, y < z → z ≤ Q.n → ¬Chain Q 1 z i := by
  intro z hz hz' c
  have d := w.result.forest hz' c (by omega : i ≤ y+1) hz
  exact last (Nat.lt_succ_self _) (by have := w.anchor';omega)
    (d.same fun _ _ he => (w.lower_below (by omega)).symm)

theorem Edit.fixed_pair (w : Edit P Q X Z C G d a s p q) (hy : y < G.root)
    (d : Pair Q r i y) : Pair P r i y := by
  have lt := d.lt
  exact ⟨d.row,d.pos,lt,by have := w.anchor';omega,
    d.path.same (fun _ _ he => w.frame (by omega) _),
    by rw [w.frame (by omega : i < G.root),w.frame hy,d.eq]⟩

namespace Update

theorem earlierEnd (w : Update P Q X Z C G d a s p q e f g)
    (hi : i < G.root) (hy : y < G.root) (he : y ≤ f i) : y ≤ g i := by
  rw [w.frontEnd hi]
  have := w.z.extent.1
  split <;> omega

theorem fixed (w : Update P Q X Z C G d a s p q e f g)
    (hy : y < G.root) (hr : 0 < r) (he : r+1 < e i) (pair : Pair Q r i y) :
    Protected Q g r i y := by
  have lt := pair.lt
  have hi : i < G.root := by omega
  have z := (w.beforeRoot pair.pos hi).safe hr he (w.fixed_pair hy pair)
  refine ⟨w.still_last hy z.1 (Nat.le_refl _),?_⟩
  rcases z.2 with t|⟨eq,ld⟩|⟨zero,k,lo,up,en⟩
  · exact .inl ⟨(control_eq (fun r => (w.frame hy r).symm)).trans t.control,
      w.still_last hy t.last (Nat.le_of_lt lt)⟩
  · exact .inr (.inl ⟨by rw [w.frontEnd hi,eq,if_neg (by have := w.anchor;omega)];omega,
      ld.same (fun _ _ => w.frame hi _) (fun _ _ => w.frame hy _)⟩)
  exact .inr (.inr ⟨by rw [←w.frame hy,zero],k,lo,
    by rw [←w.frame hy];exact up,w.earlierEnd (by have := P.le y r;omega) hy en⟩)

theorem permitted (w : Update P Q X Z C G d a s p q e f g)
    (ha : i ≤ a) (hr : r < h) (he : r+1 < e i) : Safe a s (r+1) i := by
  rcases Nat.eq_or_lt_of_le ha with eq|lt
  · rcases w.kind with ⟨_,_,es,_⟩|⟨hs,ea,es,_⟩
    · exact .of_le ha (by omega)
    have cap := (w.oldBook.at_root w.toPivot).limit w.toPivot hs
    rw [eq,ea] at he
    exact .of_le ha (by omega)
  exact .inl lt

end Update

theorem Slot.outer_pair (w : Slot P Q a s p q) (hu : 0 < u) (hr : 0 < r)
    (safe : Safe a s (r+1) i) (m : Pair Q r i (q+u)) : Pair P r i (p+u) := by
  have hv := m.le
  refine ⟨m.row,m.pos,by have := safe.le;have := w.left;omega,
    by have := w.size;omega,w.path hv hr (.inner hu)
      (.fixed (safe.lower (by omega))) m.path,?_⟩
  have k := w.tail hu hv (r+1) (by omega)
  rw [←m.eq] at k
  exact (w.at_tail (by have := m.lt;omega : i ≤ Q.n) (Nat.succ_pos r) (.fixed safe)).unique
    k w.left w.right

theorem Slot.outer_lead (w : Slot P Q a s p q) (hu : 0 < u) (hv : q+u ≤ Q.n)
    (fixed : ∀ t, r < t → P.p i t = Q.p i t) (hi : 0 < i) (ha : i ≤ a)
    (l : Lead P r i (p+u)) : Lead Q r i (q+u) := by
  intro t ht pre
  have aux : ∀ j, r < j → Link a s p q j (P.p i j) (Q.p i j) := by
    intro j hj
    rw [fixed j hj];exact .fixed (.inl (Nat.lt_of_lt_of_le (Q.lt hi _) ha))
  apply ((w.tail hu hv t (by omega)).mono (aux t ht) w.left w.right).mp
  apply l _ ht
  intro k hk hk'
  have z := w.tail hu hv k (by omega)
  rw [pre k hk hk'] at z
  exact z.unique (aux k hk) w.left w.right

end BM.Table
