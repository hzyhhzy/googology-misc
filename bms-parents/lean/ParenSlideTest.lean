import ParenNeededCopy
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- Internal nearest tests with separate cutoffs for the
intermediate column and for the target of the edge. -/
def HighTest (P : Table h) (i k x : Nat) :=
  ∀ ⦃y r⦄, i≤y → y<x → 1<r → k≤P.p x r → P.p x r<y →
    Chain P (r-1) x y → P.p x r≤P.p y r

theorem Calm.test (v : Calm P i x) : HighTest P i i x :=
  fun _ _ _ l h u g c => v.high h u g l c

theorem HighTest.relax (v : HighTest P i k x) (a : i≤j) (b : k≤m) : HighTest P j m x :=
  fun _ _ l g h u t c => v (Nat.le_trans a l) g h (Nat.le_trans b u) t c

theorem Slide.test (w : Slide U X a d s) (v : HighTest X i k X.n)
    (earlier : Calm X 0 a) : HighTest U i k U.n := by
  intro y r iy yn h g l e
  have a0 := w.le
  have tr := w.emb.path (Nat.le_refl _) e
  rw [move_ge a0,←w.len] at tr
  by_cases lo : U.n=a ∧ r<s
  · obtain ⟨z,t⟩ := lo
    rw [z] at yn g l e ⊢
    have c : Chain X (r-1) a y := e.same (by
      intro j _ j0
      rcases Nat.eq_or_lt_of_le j0 with eq|lt
      · exact w.old (.inr ⟨eq,by omega⟩)
      exact w.old (.inl lt))
    rw [←w.old (.inr ⟨rfl,t⟩)] at l ⊢
    rw [←w.old (.inl yn)]
    exact earlier.high h (Nat.zero_le _) l yn c
  have source : X.p X.n r=move a d (U.p U.n r) := by
    rw [w.len];exact w.row w.le (Nat.le_refl _) (by omega)
  have top : k≤X.p X.n r := by
    rw [source];exact Nat.le_trans g (move_low _ _ _)
  by_cases mid : y=a ∧ r<s
  · obtain ⟨rfl,t⟩ := mid
    rw [move_self] at tr
    rw [move_lt l] at source
    rw [←w.old (.inr ⟨rfl,t⟩),←source]
    exact v iy (by rw [w.len];omega) h top (by omega) (tr.trans (w.low (by omega)))
  have y0 : X.p (move a d y) r=move a d (U.p y r) := by
    rcases Nat.lt_or_ge y a with lt|ge
    · rw [move_lt lt,w.old (.inl lt),move_lt (Nat.lt_of_le_of_lt (U.le _ _) lt)]
    rw [move_ge ge]
    exact w.row ge (Nat.le_of_lt yn) (by omega)
  have z := v (Nat.le_trans iy (move_low a d y)) (by rw [w.len];exact Nat.lt_of_lt_of_eq (move_mono yn) (move_ge a0 d)) h top (by rw [source];exact move_mono l) tr
  rw [source,y0] at z
  exact move_le_iff.mp z

end BM.Table
