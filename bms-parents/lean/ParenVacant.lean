import ParenOld
/-!
Persistence of the interval of addresses unused by subsequent
copies. When the old cut is the left end of a copy, only the
inherited rows need a separate bound.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


theorem Live.vacant (hl : P.Live) (le : P.root ≤ a) : Vacant P.turn a P.n := by
  intro i lo hi r _
  rw [turn_n] at hi
  have := hl.root_w
  let y := i-P.w
  have f : P.root < y := by unfold y;omega
  rw [show i = y+P.w by unfold y;omega, hl.turn_copy f (by unfold y;omega)]
  unfold move;split <;> omega

theorem Vacant.step (w : Vacant P a m) (hl : P.Live) (cut : m ≤ P.root)
    (old : P.root = m → ∀ r, P.top ≤ r → P.p m r < a) :
    Vacant P.turn a m := by
  intro i lo hi r hr
  rw [turn_n] at hi
  have := hl.root_w
  rcases Nat.lt_trichotomy i P.n with l|e|g
  · rw [turn_old l];exact w lo (by omega) hr
  · rw [e,hl.turn_seam,seam]
    split
    · exact w (by omega) (Nat.le_refl _) hr
    rename_i h
    rcases Nat.eq_or_lt_of_le cut with eq|gt
    · rw [←eq];exact .inl (old eq.symm r (by omega))
    exact w gt (Nat.le_of_lt hl.lt) hr
  let y := i-P.w
  have f : P.root < y := by unfold y;omega
  have q : y ≤ P.n := by unfold y;omega
  have := w (by omega : m < y) q hr
  rw [show i = y+P.w by unfold y;omega,hl.turn_copy f q]
  unfold move;split <;> omega

theorem Vacant.pump (w : Vacant P a m) (hl : P.Live) (cut : m = P.root)
    (old : ∀ r, P.top ≤ r → P.p m r < a) (k : Nat) :
    Vacant (P.pump k) a m := by
  induction k with
  | zero => exact w
  | succ k ih =>
    apply ih.step (hl.pump _) (by rw [hl.pump_root];omega)
    intro _ r h
    rw [hl.pump_top] at h
    rw [pump_old (by have := hl.lt;omega : m < P.n)]
    exact old r h

theorem Vacant.cap (w : Vacant P a m) (ha : 0 < a) (_hx : m ≤ x) (hx' : x ≤ P.n)
    (hs : s ≤ h) : Vacant (P.cap x s) a m := by
  intro i lo hi r hr
  rw [cap_n hx'] at hi
  by_cases e : i ≤ x
  · rw [cap_old e hx'];exact w lo (by omega) hr
  rw [show i=x+1 by omega,cap_last hx' hs hr];split <;> omega

theorem Twin.vacant (c : Twin P Q b t) (w : Vacant P a m) (lo : m ≤ b)
    (oldb : m = b → ∀ r, t < r → P.p m r < a ∨ m ≤ P.p m r) :
    Vacant Q a m := by
  intro i y hi r hr
  have l := c.len
  have e := c.lt
  by_cases old : i ≤ b
  · rw [c.old old];exact w y (by omega) hr
  by_cases tip : i = b+1
  · rw [tip,c.tip _ hr]
    by_cases eq : m = b
    · split
      · omega
      rename_i h
      rw [←eq];exact oldb eq _ (by omega)
    have := w (by omega : m < b) (by omega) hr
    split <;> omega
  have off := w (by omega : m < i-1) (by omega) hr
  by_cases endi : i = Q.n
  · subst i
    rw [l,Nat.add_sub_cancel] at off
    rw [c.last _ hr];unfold move;repeat' first | split | omega
  rw [show i = (i-1)+1 by omega,c.copy (by omega : b < i-1) (by omega) _ hr]
  unfold move;split <;> omega

end BM.Table
