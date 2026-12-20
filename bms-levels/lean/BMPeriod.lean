import BMCompare
/-!
Periodic addresses in the genuine expansion. All comparisons include the
head-to-head case even when the controlling row is the first row.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r : Nat} {P Q : Table h}

theorem Live.bound_copy (hl : P.Live) (ha : a < P.n) (hi : i ≤ k) :
    a+i*P.w ≤ (P.expand k).n := by
  rw [hl.expand_n]
  have := Nat.mul_le_mul_right P.w hi
  omega

theorem Live.bound_seam (hl : P.Live) (hn : P.n+i*P.w ≤ (P.expand k).n) :
    i+1 ≤ k := by
  rw [hl.expand_n] at hn
  by_cases e : k ≤ i
  · have := Nat.mul_le_mul_right P.w e
    have := hl.npos
    omega
  omega

theorem Live.head_succ (hl : P.Live) (i : Nat) :
    P.root+(i+1)*P.w = P.n+i*P.w := by
  rw [Nat.succ_mul]
  have := hl.root_w
  omega

theorem Live.block (hl : P.Live) (hx : P.root ≤ x) (hu : x ≤ (P.expand k).n) :
    ∃ i a, i ≤ k ∧ P.root ≤ a ∧ a < P.n ∧ x = a+i*P.w := by
  rw [hl.expand_n] at hu
  induction k with
  | zero =>
    rw [Nat.zero_mul] at hu
    have := hl.npos
    exact ⟨0,x,Nat.le_refl _,hx,by omega,by simp⟩
  | succ k ih =>
    by_cases e : x < P.n+k*P.w
    · obtain ⟨i,a,hi,ha,ha',eq⟩ := ih (by omega)
      exact ⟨i,a,by omega,ha,ha',eq⟩
    have := hl.head_succ k
    have := hl.npos
    exact ⟨k+1,x-(k+1)*P.w,Nat.le_refl _,by omega,by omega,by omega⟩

theorem Live.block_lt (hl : P.Live) (ha : a < P.n) (hb : P.root ≤ b) (hij : i < j) :
    a+i*P.w < b+j*P.w := by
  have := hl.head_succ i
  have := Nat.mul_le_mul_right P.w (show i+1 ≤ j from hij)
  omega

theorem Live.index_le (hl : P.Live) (ha : P.root ≤ a) (hb : b < P.n)
    (le : a+i*P.w ≤ b+j*P.w) : i ≤ j := by
  by_cases h : j < i
  · exact False.elim (Nat.not_lt_of_ge le (hl.block_lt hb ha h))
  omega

theorem Live.index_le_k (hl : P.Live) (ha : P.root ≤ a)
    (le : a+i*P.w ≤ (P.expand k).n) : i ≤ k := by
  rw [hl.expand_n] at le
  have := hl.npos
  exact hl.index_le ha (show P.n-1 < P.n by omega) (by omega)

theorem Live.seam_low (hl : P.Live) (hi : i+1 ≤ k) (hr : r < P.top) :
    (P.expand k).p (P.n+i*P.w) r = move P.root (i*P.w) (P.p P.n r) := by
  rw [← hl.head_succ,hl.expand_link hi hr]

theorem Live.seam_high (hl : P.Live) (hi : i+1 ≤ k) (hr : P.top ≤ r) :
    (P.expand k).p (P.n+i*P.w) r = P.p P.root r := by
  rw [← hl.head_succ,hl.expand_head hi hr]

theorem Live.seam_lt (hl : P.Live) (hi : i+1 ≤ k) :
    (P.expand k).p (P.n+i*P.w) P.top < move P.root (i*P.w) (P.p P.n P.top) := by
  rw [hl.seam_high hi (Nat.le_refl _),← hl.root_eq,move_self]
  have := P.lt hl.pos P.top
  omega

theorem Live.period (hl : P.Live) (hij : i ≤ j) (ht : 0 < t)
    (ht' : P.root+j*P.w+t ≤ (P.expand k).n) (r : Nat) :
    (P.expand k).p (P.root+j*P.w+t) r =
      move (P.root+i*P.w) (P.root+j*P.w-(P.root+i*P.w))
        ((P.expand k).p (P.root+i*P.w+t) r) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  have add : ∀ z, (z+d)*P.w = z*P.w+d*P.w := fun _ => Nat.add_mul _ _ _
  rw [add] at ht' ⊢
  have eq : P.root+(i*P.w+d*P.w)-(P.root+i*P.w) = d*P.w := by omega
  rw [eq]
  obtain ⟨l,a,hlk,ha,ha',e⟩ := hl.block (show P.root ≤ P.root+i*P.w+t by omega)
    (by omega : P.root+i*P.w+t ≤ (P.expand k).n)
  have ei : i ≤ l := hl.index_le (Nat.le_refl _) ha' (by omega)
  have e' : P.root+(i*P.w+d*P.w)+t = a+(l+d)*P.w := by rw [add]; omega
  have el : l+d ≤ k := hl.index_le_k ha (by omega)
  rw [e,e']
  have compose : ∀ u, i ≤ u → ∀ y,
      move P.root ((u+d)*P.w) y =
        move (P.root+i*P.w) (d*P.w) (move P.root (u*P.w) y) := by
    intro u iu y
    have := Nat.mul_le_mul_right P.w iu
    rw [add]
    unfold move
    split <;> split <;> omega
  rcases Nat.eq_or_lt_of_le ha with ha | ha
  · subst a
    by_cases hr : r < P.top
    · have el' : i < l := by
        by_cases he : i = l
        · subst i; omega
        omega
      obtain _ | q := l
      · omega
      rw [show q+1+d = q+d+1 by omega,hl.expand_link (by omega : q+d+1 ≤ k) hr,
        hl.expand_link hlk hr]
      exact compose q (by omega) _
    rw [hl.expand_head el (by omega : P.top ≤ r),
      hl.expand_head hlk (by omega : P.top ≤ r),move_lt (by have := P.lt hl.pos r; omega)]
  rw [hl.expand_copy ha ha' el,hl.expand_copy ha ha' hlk]
  exact compose l ei _

theorem Live.period_first (hl : P.Live) (ht : 0 < t)
    (ht' : P.n+t ≤ (P.expand k).n) (r : Nat) :
    (P.expand k).p (P.n+t) r = move P.root P.w ((P.expand k).p (P.root+t) r) := by
  have hw := hl.root_w
  have e := hl.period (by omega : 0 ≤ 1) ht
    (by simpa [hw] using ht' : P.root+1*P.w+t ≤ (P.expand k).n) r
  simpa [hw,show P.n-P.root = P.w from rfl] using e

theorem Live.head_path (hl : P.Live) (hm : P.Marked) (hr : r < P.top)
    (hij : i ≤ j) (hjk : j ≤ k) :
    Chain (P.expand k) r (P.root+j*P.w) (P.root+i*P.w) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨l,hk⟩ := Nat.exists_eq_add_of_le hjk
  have c := (hl.pump i).expand_ret (hm.pump hl i)
    (by rw [hl.pump_top]; exact hr : r < (P.pump i).top) (by omega : d ≤ d+l)
  rw [hl.expand_add,hl.pump_root,hl.pump_w] at c
  rw [hk,Nat.add_mul,← Nat.add_assoc P.root,Nat.add_assoc i]
  exact c

end BM.Table
