import BMSplit
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

namespace Split

theorem lim_lo (_w : Split P Q a t l) : a ≤ P.limit a t l i r := by
  unfold limit;split <;> omega

theorem lim_hi (_w : Split P Q a t l) : P.limit a t l i r ≤ a+1 := by
  unfold limit;split <;> omega

theorem more (w : Split P Q a t l) (hi : a < i) (hi' : i ≤ P.n)
    (hr : 0 < r) (hp : a < P.p i r) : Q.p (i+1) r = P.p i r + 1 := by
  rw [w.shift hi hi' _ hr,move_ge (Nat.le_trans w.lim_hi hp)]

theorem less (w : Split P Q a t l) (hi : a < i) (hi' : i ≤ P.n)
    (hr : 0 < r) (hp : P.p i r < a) : Q.p (i+1) r = P.p i r := by
  rw [w.shift hi hi' _ hr,move_lt (Nat.lt_of_lt_of_le hp w.lim_lo)]

theorem after (w : Split P Q a t l) (hi : a < i) (hi' : i ≤ P.n) (hr : 0 < r)
    (hp : a < y) : Q.p (i+1) r = y+1 ↔ P.p i r = y := by
  by_cases hl : a < P.p i r
  · rw [w.more hi hi' hr hl];omega
  rw [w.shift hi hi' _ hr]
  have := move_high (P.limit a t l i r) 1 (P.p i r)
  omega

theorem control (w : Split P Q a t l) (hi : a < i) (hi' : i ≤ P.n) :
    Q.control (i+1) = P.control i := by
  apply control_unique
  · by_cases hz : P.control i = 0
    · exact .inl hz
    right
    rw [w.shift hi hi' _ (Nat.pos_of_ne_zero hz)]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (P.at_control hz))
      (move_low _ _ _))
  intro r hr
  rw [w.shift hi hi' _ (by omega),P.above_control hr,move_lt (Nat.lt_of_lt_of_le w.pos w.lim_lo)]

theorem forward (w : Split P Q a t l) (hx : x ≤ P.n) (c : Chain P 1 x y) :
    Chain Q 1 (move (a+1) 1 x) (move (a+1) 1 y) := by
  apply c.map
  intro i _ hi
  by_cases he : i ≤ a
  · rw [move_lt (by omega : i < a+1),move_lt (by have := P.le i 1;omega : P.p i 1 < a+1),
      ← w.old he]
    exact .one _ _ _
  rw [move_ge (by omega : a+1 ≤ i)]
  apply Chain.step
  rw [w.shift (by omega) (by omega) _ (by omega)]
  by_cases e : i ≤ l ∧ ¬(i = l ∧ 1 = (P.take l).top ∧ (P.take l).Except a t)
  · unfold limit
    rw [if_pos e]
    rcases Nat.lt_trichotomy (P.p i 1) a with lt|eq|gt
    · rw [move_lt lt,move_lt (by omega : P.p i 1 < a+1)];exact .refl _
    · rw [eq,move_self,move_lt (Nat.lt_succ_self _)]
      apply Chain.step
      rw [w.low (by omega : 0 < 1) w.row];exact .refl _
    rw [move_ge (Nat.le_of_lt gt),move_ge gt];exact .refl _
  unfold limit;rw [if_neg e];exact .refl _

theorem backward (w : Split P Q a t l) (hx : x ≤ P.n) (hy : a < y)
    (c : Chain Q 1 (x+1) (y+1)) : Chain P 1 x y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have := c.le
    by_cases e : x = y
    · rw [e];exact .refl _
    have z := c.next (by omega)
    have hp := z.le
    rw [w.shift (by omega) hx _ (by omega)] at hp
    have := move_high (P.limit a t l x 1) 1 (P.p x 1)
    rw [w.more (by omega) hx (by omega) (by omega)] at z
    exact .step (ih _ (P.lt (by omega) _) (Nat.le_trans (P.le _ _) hx) z)

theorem ordinary (w : Split P Q a t l) : Q.Ordinary := by
  apply w.slot.flip.ordinary w.ord (w.twin.ordinary (w.ord.take _))
  · intro hq
    rw [w.len] at hq
    have e := w.ord (l+1) (by omega) 0
    rw [P.base,Nat.add_sub_cancel] at e
    have c := w.forward w.le e
    have d := w.edge w.ord.marked (Nat.lt_succ_self _) (by omega) (by omega) e.le
    rw [move_ge w.lt] at c
    rw [w.outer (Nat.lt_succ_self _) (by omega) (by omega)]
    exact c
  rw [←w.old (Nat.le_refl _)]
  exact .one _ _ _

theorem rank [R : Rank h] (w : Split P Q a t l) : P ≈ʳ Q := by
  obtain ⟨d,b,z⟩ := w.data
  exact z.extend w.twin w.slot w.ord.marked

end Split
end BM.Table
