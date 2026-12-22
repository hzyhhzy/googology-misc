import HardyDelay

namespace SCG.Hardy
open scoped Classical
noncomputable section


/-- The value of one final ω^d summand, with successor and limit
steps taken according to the BM4 convention. -/
def repeatFrom (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | r+1,n => repeatFrom f r (f n)

def pulse : ℕ → ℕ → ℕ
  | 0, n => n+1
  | k+1, n => repeatFrom (pulse k) (n+1) n

namespace repeatFrom
variable {f : ℕ → ℕ} {a b m n : ℕ}

theorem last (f : ℕ → ℕ) (a n : ℕ) : repeatFrom f (a+1) n = f (repeatFrom f a n) := by
  induction a generalizing n with
  | zero => rfl
  | succ a ih => exact ih _

theorem up (h : ∀ t, t < f t) (n a : ℕ) : n ≤ repeatFrom f a n := by
  induction a with
  | zero => exact le_rfl
  | succ a ih => rw [last]; exact ih.trans (h _).le

theorem grow (h : Monotone f) (e : m ≤ n) (a : ℕ) : repeatFrom f a m ≤ repeatFrom f a n := by
  induction a with
  | zero => exact e
  | succ a ih => rw [last,last]; exact h ih

theorem long (h : ∀ t, t < f t) (e : a ≤ b) (n : ℕ) : repeatFrom f a n ≤ repeatFrom f b n := by
  induction b, e using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [last]; exact ih.trans (h _).le

theorem shift (h : ∀ t, t < f t) (u : Monotone f) (r : a ≤ b) (e : m ≤ n) :
    repeatFrom f a m ≤ repeatFrom f b n := (grow u e a).trans (long h r _)

end repeatFrom

namespace pulse
variable {k l m n : ℕ}

theorem above (k n : ℕ) : n < pulse k n := by
  induction k generalizing n with
  | zero => exact Nat.lt_succ_self _
  | succ k ih =>
    change n < repeatFrom (pulse k) n (pulse k n)
    exact (ih n).trans_le (repeatFrom.up ih _ _)

theorem mono (k : ℕ) : Monotone (pulse k) := by
  induction k with
  | zero => exact fun _ _ h => Nat.succ_le_succ h
  | succ k ih =>
    intro m n h
    exact repeatFrom.shift (above k) ih (Nat.succ_le_succ h) h

theorem step (k n : ℕ) : pulse k n ≤ pulse (k+1) n := repeatFrom.up (above k) _ _

theorem height (u : k ≤ l) (n : ℕ) : pulse k n ≤ pulse l n := by
  induction l, u using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact ih.trans (step ..)

theorem twice (k : ℕ) (u : 0 < n) : pulse k (pulse k n) ≤ pulse (k+1) n :=
  repeatFrom.long (above k) (show 2 ≤ n+1 by omega) n

theorem next (k : ℕ) (u : 0 < n) : pulse k (n+1) ≤ pulse (k+1) n :=
  (mono k (show n+1 ≤ pulse k n from above ..)).trans (twice k u)

theorem combine (k : ℕ) (u : 0 < n) : pulse k (pulse k n+1) ≤ pulse (k+2) n :=
  (next k (u.trans (above k n))).trans
    ((mono (k+1) (step ..)).trans (twice _ u))

theorem le_at (k : ℕ) (p : 0 < n) : k ≤ pulse k n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact (Nat.succ_le_succ ih).trans ((above ..).trans_le (twice k p))

theorem initial (n : ℕ) : pulse 1 n = 2*n+1 := by
  have t : ∀ m r, repeatFrom (pulse 0) m r = r+m := by
    intro m r
    induction m with
    | zero => rfl
    | succ m ih => rw [repeatFrom.last, ih];rfl
  rw [show pulse 1 n = repeatFrom (pulse 0) (n+1) n from rfl,t]
  omega

theorem exp (p : 2 ≤ k) (n : ℕ) : 2^n ≤ pulse k n := by
  apply le_trans _ (height p n)
  have t : ∀ m r, repeatFrom (pulse 1) m r = loop m r := by
    intro m r
    induction m generalizing r with
    | zero => rfl
    | succ m ih => rw [repeatFrom,initial,loop,ih]
  exact (loop_ge n).trans_eq (t _ _).symm

end pulse

#print axioms pulse.combine
#print axioms pulse.exp

end
end SCG.Hardy
