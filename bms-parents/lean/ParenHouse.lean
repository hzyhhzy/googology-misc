import ParenBed
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Tended.uniform (z : Tended P f) (hi : 0<i) (n : i≤P.n) : Uniform f i (f i) := by
  intro j hj he
  rcases Nat.eq_or_lt_of_le hj with e|l
  · rw [e]
  exact z.flat hi l he (Nat.le_trans he (z.endAt hi n).le)

theorem Tended.clear (z : Tended P f) (w : Wall P a p) (free : 0<a → f a≤p) :
    ClearAt f p := by
  intro i hi ip
  have n := w.le
  apply Nat.le_of_not_gt
  intro e
  have m := (z.endAt hi (by omega)).le
  obtain ⟨h,g⟩ := z.family hi (by omega : i<p+1) e (by omega)
  have l := w.edge (Nat.lt_succ_self _) (by omega) (Nat.le_of_lt_succ (P.lt (Nat.succ_pos p) 1))
  have := Nat.le_trans (z.mono h l (Nat.le_trans w.base w.le)) (free (Nat.lt_of_lt_of_le h l))
  omega

theorem Tended.bed (z : Tended P f) (hi : 0<i) (n : i≤P.n) (d : Start f i) :
    Bed P i (f i) := by
  have c := z.endAt hi n
  have o := c.le
  refine ⟨⟨hi,c.base,o,?_,fun _ h e => z.first hi h e,?_,z.screen hi n⟩,c,z.watch hi n⟩
  · intro x hx xt
    obtain ⟨v,e⟩ := z.family hi hx xt (by omega)
    by_cases l : P.p x 1<i
    · have := d v (Nat.le_sub_one_of_lt l)
      omega
    omega
  intro x y r hy yx xt hr ey t
  have e := z.uniform hi n hy (by omega)
  exact z.higher (by omega) yx (by omega) hr ey t

theorem Tended.locate (z : Tended P f) (hj : 0<j) (n : j≤P.n) :
    ∃ i, i≤j ∧ j≤f i ∧ Start f i ∧ Bed P i (f i) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : Start f j
    · exact ⟨j,Nat.le_refl _,(z.endAt hj n).base,e,z.bed hj n e⟩
    have pick : ∃ i, 0<i ∧ i<j ∧ j≤f i := by
      by_cases p : ∃ i, 0<i ∧ i<j ∧ j≤f i
      · exact p
      apply False.elim (e _)
      intro i hi ij
      exact Nat.le_of_not_gt fun h => p ⟨i,hi,by omega,by omega⟩
    obtain ⟨i,hi,l,r⟩ := pick
    obtain ⟨k,ki,ik,g,b⟩ := ih i l hi (by omega)
    have := z.uniform b.pos (Nat.le_trans ki (by omega)) ki ik
    exact ⟨k,by omega,by omega,g,b⟩

theorem Tended.house (z : Tended P f) (hi : 0<i) (n : i≤P.n) : Housed P f i := by
  obtain ⟨k,l,r,_,b⟩ := z.locate hi n
  exact ⟨k,_,l,r,b,z.uniform b.pos (by omega)⟩

theorem Housed.atEnd (z : Housed P f i) :
    ∃ a, a≤i ∧ i≤f i ∧ Bed P a (f i) ∧ Uniform f a (f i) := by
  obtain ⟨a,t,l,r,b,g⟩ := z
  rw [g l r];exact ⟨a,l,r,b,g⟩

end BM.Table
