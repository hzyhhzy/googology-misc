import BMUnsplit
/-!
A separating column only permits a low-row match at an exhausted
controller in the last column of its tree. Unseparated intermediate
rows will be checked against the original list of matches.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

def Risk (P : Table h) (i r : Nat) := ∃ y, Pair P r i y

structure Terminal (P : Table h) (i y s : Nat) : Prop where
  control : P.control y = s
  last : ∀ ⦃z⦄, y < z → z ≤ P.n → ¬Chain P 1 z i

def Sheltered (P : Table h) (i : Nat) : Prop :=
  ∀ ⦃r y⦄, 0 < r → r+1 < P.incoming i → Pair P r i y → Terminal P i y (r+1)

theorem Slot.closed (w : Slot P Q a s p q) (hx : p < x) (hx' : x ≤ P.n)
    (hy : a < y) (hy' : y ≤ p) (hr : 0 < r) : ¬Chain P r x y := by
  intro h
  obtain ⟨z,c,hz,hp,d⟩ := h.crossed (Nat.lt_succ_of_le hy') hx
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show p ≤ z by omega)
  have hz' := c.le
  have := w.size
  subst z
  have hp' := ((w.tail (by omega : 0 < u) (by omega) r hr).same (by omega)).2.le
  have := d.le
  omega

theorem Pair.ancestor (d : Pair P r i y) (mp : P.Marked) (hr : 0 < r) :
    Chain P 1 y i := mp.mono d.le d.path hr

namespace Split

theorem right_inc (w : Split P Q a t l) (hi : a ≤ i) :
    Q.incoming (i+1) ≤ P.incoming i := by
  have c := w.inc (Nat.succ_pos i) (by omega)
  rw [crush,if_neg (by omega : ¬i+1 ≤ a),Nat.succ_sub_one] at c
  exact c

theorem shelter (w : Split P Q a t l) (hi : a < i) (b : P.Sheltered i) :
    Q.Sheltered (i+1) := by
  intro r y hr he d
  have hx := d.lt
  have hy := d.le
  rw [w.len] at hy
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  have c := w.pair d hr (by omega) (by omega)
  change Pair P r (crush a (i+1)) (crush a (x+1)) at c
  rw [crush,if_neg (by omega : ¬i+1 ≤ a),Nat.add_sub_cancel,crush,
    if_neg (by omega : ¬x+1 ≤ a),Nat.add_sub_cancel] at c
  have z := b hr (Nat.lt_of_lt_of_le he (w.right_inc (Nat.le_of_lt hi))) c
  refine ⟨(w.control (by omega : a < x) (by omega)).trans z.control,?_⟩
  intro y hy hy' chain
  rw [w.len] at hy'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  exact z.last (by omega : x < v) (by omega) (w.backward (by omega) hi chain)

theorem from_tip (w : Split P Q a t l) (d : Pair Q r (a+1) x) (hr : 0 < r)
    (ht : t < r+1) : P.Risk a r := by
  have c := w.pair d hr (by omega) (by omega)
  rw [crush,if_neg (Nat.not_succ_le_self _),Nat.add_sub_cancel] at c
  exact ⟨_,c⟩

theorem tipped (w : Split P Q a t l)
    (safe : ∀ r, t < r+1 → r+1 < P.incoming a → ¬P.Risk a r) : Q.Sheltered (a+1) := by
  intro r x hr he d
  have ht : r+1 ≤ t := by
    by_cases h1 : t < r+1
    · exact False.elim (safe r h1 (Nat.lt_of_lt_of_le he (w.right_inc (Nat.le_refl _)))
        (w.from_tip d hr h1))
    omega
  have hy := d.lt
  have hx := d.le
  have path := d.ancestor w.ordinary.marked hr
  have hl : x ≤ l+1 := Nat.le_of_not_gt fun h =>
    w.slot.flip.closed h hx (Nat.lt_succ_self _) (Nat.succ_le_succ w.base) (by omega) path
  have eq := d.eq
  rw [w.low (by omega : 0 < r+1) ht] at eq
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  have ey : y = l := by
    by_cases e1 : y < l
    · rw [w.inner (by omega) e1 (by omega)] at eq
      unfold move at eq
      split at eq <;> omega
    omega
  subst y
  rw [w.last (by omega)] at eq
  split at eq
  · rename_i hm
    have h1 : (P.take l).top = P.control l := by
      unfold top
      rw [take_n,Nat.min_eq_left w.le]
      exact control_eq (P.take_p (Nat.le_refl _))
    refine ⟨(w.control w.lt w.le).trans (h1.symm.trans hm.1.symm),?_⟩
    intro z hz hz'
    exact w.slot.flip.closed hz hz' (Nat.lt_succ_self _) (Nat.succ_le_succ w.base) (by omega)
  unfold move at eq;split at eq <;> omega

theorem risk (w : Split P Q a t l) (hi : i ≤ a) (hr : 0 < r) (e : i = a → r+1 ≤ t)
    (d : Q.Risk i r) : P.Risk i r := by
  obtain ⟨x,hx⟩ := d
  have c := w.pair hx hr (by omega) (by
    intro eq ex
    have eq' := hx.eq
    rw [ex,w.low (by omega : 0 < r+1) (e eq)] at eq'
    have := Q.lt hx.pos (r+1);omega)
  rw [crush,if_pos hi] at c
  exact ⟨_,c⟩

end Split
end BM.Table
