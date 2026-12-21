import ParenBand
/-!
A greedy expansion cropped to the width of its target.
Cuts in the prefix contribute at most one partial copy.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Band.shift (w : Band P n t m) (l : P.Live) (hi : n ≤ i) (hu : i ≤ P.n)
    (j : Nat) (hr : 0 < r) (low : move P.root (j*P.w) (P.p i r) < n) :
    Safe t m r (move P.root (j*P.w) (P.p i r)) := by
  rcases Nat.lt_or_ge (P.p i r) P.root with lt|le
  · rw [move_lt lt] at low ⊢;exact w.outer hi hu hr low
  rw [move_ge le] at low ⊢
  cases j
  · simp only [Nat.zero_mul,Nat.add_zero] at low ⊢
    exact w.outer hi hu hr low
  rw [Nat.succ_mul] at low
  have := l.root_w
  have := w.start
  omega

theorem Band.roll (w : Band P n t m) (l : P.Live) (high : n ≤ P.root ∨ 1 < P.top)
    (hx : P.n ≤ x) (cap : x+t < n+n) : Band (P.roll x) n t m := by
  have len := l.roll_n x
  have a := w.start
  have b := w.before
  have c := l.lt
  have old : ∀ i, i ≤ (P.roll x).n → i ≤ (P.expand x).n :=
    fun _ hi => Nat.le_trans hi (((P.expand x).take_pre x).le)
  refine ⟨(w.ord.expand _).take _,w.pos,b,by omega,by omega,?_,?_⟩
  · intro i hi hu
    rw [Table.roll,(P.expand x).take_p (by omega : i ≤ x)]
    by_cases h : i < P.n
    · rw [expand_old h];exact w.first hi (by omega)
    obtain ⟨j,y,hj,hy,hy',rfl⟩ := l.block (by omega : P.root ≤ i) (old _ hu)
    obtain _|j := j
    · simp only [Nat.zero_mul,Nat.add_zero] at h;omega
    rcases Nat.eq_or_lt_of_le hy with eq|lt
    · subst y
      rcases high with e|e
      · have z := l.expand_head (r := 1) hj
        by_cases one : 1 < P.top
        · have := l.head_low w.mp hj one;omega
        rw [z (by omega : P.top ≤ 1)]
        exact w.first e (by omega)
      rw [l.expand_link hj e]
      have := w.first a (Nat.le_refl _)
      unfold move;split <;> omega
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hy
    rw [Nat.add_right_comm]
    apply Nat.le_trans _ (l.in_block w.mp hj hy' (by omega : 0 < q) w.ord)
    rw [l.head_succ];omega
  intro i r hi hu hr
  rw [Table.roll,(P.expand x).take_p (by omega : i ≤ x)]
  by_cases h : i < P.n
  · rw [expand_old h];exact w.outer hi (by omega) hr
  obtain ⟨j,y,hj,hy,hy',rfl⟩ := l.block (by omega : P.root ≤ i) (old _ hu)
  obtain _|j := j
  · simp only [Nat.zero_mul,Nat.add_zero] at h;omega
  rcases Nat.eq_or_lt_of_le hy with eq|lt
  · subst y
    rcases Nat.lt_or_ge r P.top with e|e
    · rw [l.expand_link hj e];exact w.shift l a (Nat.le_refl _) j hr
    rw [l.expand_head hj e]
    by_cases le : n ≤ P.root
    · exact w.outer le (by omega) hr
    have := w.root_le l (by omega)
    have := P.lt l.pos r
    intro _;left;omega
  rw [l.expand_copy lt hy' hj]
  by_cases le : n ≤ y
  · exact w.shift l le (by omega) _ hr
  have := w.root_le l (by omega)
  intro he
  unfold move at he ⊢
  rw [Nat.succ_mul] at he ⊢
  have := l.root_w
  split at he
  · rename_i hq
    rw [if_pos hq]
    left;omega
  omega

end BM.Table
