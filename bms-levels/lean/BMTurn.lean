import BMTable
/-!
One turn creates one copy, keeping the translated controlling column
at the far right. A genuine expansion is a finite number of turns and
deletion of that final controller. This avoids division in proofs.
-/

namespace BM
set_option autoImplicit false

def move (u d i : Nat) : Nat := if i < u then i else i + d

variable {u d i j : Nat}

theorem move_lt (hi : i < u) (d : Nat) : move u d i = i := by simp [move, hi]

theorem move_ge (hi : u ≤ i) (d : Nat) : move u d i = i+d := by simp [move, Nat.not_lt.mpr hi]

theorem move_mono {u d : Nat} (hij : i < j) : move u d i < move u d j := by
  unfold move
  split <;> split <;> omega

theorem move_low (u d i : Nat) : i ≤ move u d i := by unfold move; split <;> omega

theorem move_high (u d i : Nat) : move u d i ≤ i + d := by unfold move; split <;> omega

@[simp] theorem move_zero (u i : Nat) : move u 0 i = i := by simp [move]

@[simp] theorem move_self (u d : Nat) : move u d u = u+d := move_ge (Nat.le_refl _) _

@[simp] theorem move_move (u d a i : Nat) :
    move (u+d) a (move u d i) = move u (d+a) i := by
  unfold move
  split <;> split <;> omega

namespace Table

variable {h : Nat} {P A B C : Table h} {r s k : Nat}

def top (P : Table h) := P.control P.n
def Live (P : Table h) := 0 < P.top
instance : Decidable P.Live := inferInstanceAs (Decidable (0 < P.top))
def root (P : Table h) := if P.Live then P.p P.n P.top else 0
def w (P : Table h) := P.n - P.root

theorem top_le (P : Table h) : P.top ≤ h := P.control_le P.n

theorem top_zero (hr : P.top < r) : P.p P.n r = 0 := P.above_control hr

theorem Live.root_eq (hl : P.Live) : P.root = P.p P.n P.top := if_pos hl

theorem Live.pos (hl : P.Live) : 0 < P.root := by
  rw [hl.root_eq]
  exact Nat.pos_of_ne_zero (P.at_control (Nat.ne_of_gt hl))

theorem Live.lt (hl : P.Live) : P.root < P.n := by
  rw [hl.root_eq]
  exact P.lt_of_ne (P.at_control (Nat.ne_of_gt hl))

theorem Live.wpos (hl : P.Live) : 0 < P.w := Nat.sub_pos_of_lt hl.lt

theorem Live.npos (hl : P.Live) : 0 < P.n := Nat.lt_trans hl.pos hl.lt

theorem Live.root_w (hl : P.Live) : P.root + P.w = P.n := Nat.add_sub_of_le (Nat.le_of_lt hl.lt)

/-- First seam column. -/
def seam (P : Table h) (r : Nat) :=
  if r < P.top then P.p P.n r else P.p P.root r

def turn (P : Table h) : Table h := build h (P.n+P.w) fun i r =>
  if i < P.n then P.p i r else
  if i = P.n then P.seam r else move P.root P.w (P.p (i-P.w) r)

@[simp] theorem turn_n (P : Table h) : P.turn.n = P.n + P.w := rfl

theorem turn_old (hi : i < P.n) (r : Nat) : P.turn.p i r = P.p i r := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hh : h < r
  · rw [P.above hh, P.turn.above hh]
  by_cases hx : i = 0
  · simp [hx]
  unfold turn
  rw [build_p (by omega) (by omega) (by omega)]
  · simp [hi]
  · simp only [if_pos hi]
    exact P.lt (by omega) _

theorem Live.turn_seam (hl : P.Live) (r : Nat) : P.turn.p P.n r = P.seam r := by
  have pos : 0 < P.top := hl
  by_cases hr : r = 0
  · simp [hr, seam, pos]
  by_cases hh : h < r
  · simp only [seam, P.above hh, P.turn.above hh, ite_self]
  have hlt := hl.lt
  have hpos := hl.pos
  unfold turn
  rw [build_p (by omega) (by omega) (by omega)]
  · simp
  · simp only [Nat.lt_irrefl, if_false, if_true, seam]
    split
    · exact P.lt hl.npos _
    · exact Nat.lt_trans (P.lt hl.pos _) hl.lt

theorem Live.turn_copy (hl : P.Live) (hi : P.root < i) (hi' : i ≤ P.n) (r : Nat) :
    P.turn.p (i+P.w) r = move P.root P.w (P.p i r) := by
  have hpos := hl.pos
  have hlen := hl.root_w
  have hgt : P.n < i+P.w := by omega
  by_cases hr : r = 0
  · rw [hr, base, base, move_ge (by omega)]
    omega
  by_cases hh : h < r
  · rw [P.above hh, P.turn.above hh, move_lt hpos]
  unfold turn
  rw [build_p (by omega) (by omega) (by omega)]
  · simp [Nat.not_lt.mpr (Nat.le_of_lt hgt), Nat.ne_of_gt hgt]
  · simp only [if_neg (Nat.not_lt.mpr (Nat.le_of_lt hgt)), if_neg (Nat.ne_of_gt hgt),
      Nat.add_sub_cancel]
    have := move_high P.root P.w (P.p i r)
    have := P.lt (by omega : 0 < i) r
    omega

theorem Live.turn_top (hl : P.Live) : P.turn.top = P.top := by
  refine P.turn.control_unique (.inr ?_) ?_
  · rw [turn_n, hl.turn_copy hl.lt (Nat.le_refl _), ← hl.root_eq, move_self]
    rw [hl.root_w]
    exact Nat.ne_of_gt hl.npos
  · intro s hs
    rw [turn_n, hl.turn_copy hl.lt (Nat.le_refl _), top_zero hs, move_lt hl.pos]

theorem Live.turn (hl : P.Live) : P.turn.Live := by
  unfold Live
  rw [hl.turn_top]
  exact hl

theorem Live.turn_root (hl : P.Live) : P.turn.root = P.n := by
  rw [hl.turn.root_eq, hl.turn_top, turn_n, hl.turn_copy hl.lt (Nat.le_refl _),
    ← hl.root_eq, move_self, hl.root_w]

theorem Live.turn_w (hl : P.Live) : P.turn.w = P.w := by
  unfold w
  change P.turn.n - P.turn.root = P.w
  rw [hl.turn_root, turn_n, Nat.add_sub_cancel_left]

def pump (P : Table h) : Nat → Table h
  | 0 => P
  | k+1 => (P.pump k).turn

@[simp] theorem pump_zero (P : Table h) : P.pump 0 = P := rfl

theorem pump_succ (P : Table h) (k : Nat) : P.pump (k+1) = (P.pump k).turn := rfl

theorem pump_add (P : Table h) (k l : Nat) : P.pump (k+l) = (P.pump k).pump l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← Nat.add_assoc, pump_succ, ih, pump_succ]

theorem Live.pump (hl : P.Live) (k : Nat) : (P.pump k).Live := by
  induction k with
  | zero => exact hl
  | succ _ ih => exact ih.turn

theorem Live.pump_w (hl : P.Live) (k : Nat) : (P.pump k).w = P.w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pump_succ, (hl.pump k).turn_w, ih]

theorem Live.pump_top (hl : P.Live) (k : Nat) : (P.pump k).top = P.top := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pump_succ, (hl.pump k).turn_top, ih]

theorem Live.pump_n (hl : P.Live) (k : Nat) : (P.pump k).n = P.n + k*P.w := by
  induction k with
  | zero => simp
  | succ k ih => rw [pump_succ, turn_n, hl.pump_w, ih, Nat.succ_mul, Nat.add_assoc]

theorem Live.pump_root (hl : P.Live) (k : Nat) : (P.pump k).root = P.root + k*P.w := by
  have eq := (hl.pump k).root_w
  rw [hl.pump_n, hl.pump_w] at eq
  have := hl.root_w
  omega

theorem Live.pump_copy (hl : P.Live) (hi : P.root < i) (hi' : i ≤ P.n) (k r : Nat) :
    (P.pump k).p (i+k*P.w) r = move P.root (k*P.w) (P.p i r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pump_succ, Nat.succ_mul, ← Nat.add_assoc, show i+k*P.w+P.w = i+k*P.w+(P.pump k).w by rw [hl.pump_w]]
    rw [(hl.pump k).turn_copy (by rw [hl.pump_root]; omega) (by rw [hl.pump_n]; omega)]
    rw [hl.pump_w, hl.pump_root, ih, move_move]

theorem pump_old (hi : i < P.n) (k r : Nat) : (P.pump k).p i r = P.p i r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : P.n ≤ (P.pump k).n := by
      clear ih
      induction k with
      | zero => exact Nat.le_refl _
      | succ j hj => rw [pump_succ, turn_n]; omega
    rw [pump_succ, turn_old (by omega : i < (P.pump k).n), ih]

theorem Live.pump_old (hl : P.Live) (hi : i < P.n) (hj : j ≤ k) (r : Nat) :
    (P.pump k).p (i+j*P.w) r = (P.pump j).p (i+j*P.w) r := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pump_add, Table.pump_old (by rw [hl.pump_n]; omega)]

theorem Live.pump_head (hl : P.Live) (k : Nat) (r : Nat) (hr : P.top ≤ r) :
    (P.pump k).p (P.root+k*P.w) r = P.p P.root r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < P.top := hl
    rw [pump_succ, show P.root+(k+1)*P.w = (P.pump k).n by
      rw [hl.pump_n, Nat.succ_mul]; have := hl.root_w; omega,
      (hl.pump k).turn_seam, seam, hl.pump_top, if_neg (Nat.not_lt.mpr hr), hl.pump_root, ih]

theorem Live.pump_link (hl : P.Live) (k r : Nat) (hr : r < P.top) :
    (P.pump (k+1)).p (P.root+(k+1)*P.w) r =
      move P.root (k*P.w) (P.p P.n r) := by
  rw [pump_succ, show P.root+(k+1)*P.w = (P.pump k).n by
    rw [hl.pump_n, Nat.succ_mul]; have := hl.root_w; omega,
    (hl.pump k).turn_seam, seam, hl.pump_top, if_pos hr,
    hl.pump_n, hl.pump_copy hl.lt (Nat.le_refl _)]

def drop (P : Table h) := P.take (P.n-1)

@[simp] theorem drop_n (P : Table h) : P.drop.n = P.n-1 := Nat.min_eq_left (Nat.sub_le _ _)

theorem drop_p (hi : i < P.n) (r : Nat) : P.drop.p i r = P.p i r := P.take_p (by omega) _

def expand (P : Table h) (k : Nat) : Table h :=
  if P.Live then (P.pump k).drop else P.drop

@[simp] theorem expand_zero (P : Table h) : P.expand 0 = P.drop := by simp [expand]

theorem inert (hx : ¬P.Live) (k : Nat) : P.expand k = P.drop := if_neg hx

theorem Live.expand (hl : P.Live) (k : Nat) : P.expand k = (P.pump k).drop := if_pos hl

theorem Live.expand_n (hl : P.Live) (k : Nat) : (P.expand k).n = P.n-1+k*P.w := by
  rw [hl.expand, drop_n, hl.pump_n]
  have := hl.npos
  omega

theorem expand_old (hi : i < P.n) (k r : Nat) : (P.expand k).p i r = P.p i r := by
  by_cases hl : P.Live
  · rw [hl.expand, drop_p (by rw [hl.pump_n]; omega), pump_old hi]
  rw [inert hl, drop_p hi]

theorem Live.expand_copy (hl : P.Live) (hi : P.root < i) (hi' : i < P.n) (hj : j ≤ k)
    (r : Nat) : (P.expand k).p (i+j*P.w) r = move P.root (j*P.w) (P.p i r) := by
  rw [hl.expand, drop_p (by rw [hl.pump_n]; have := Nat.mul_le_mul_right P.w hj; omega),
    hl.pump_old hi' hj, hl.pump_copy hi (Nat.le_of_lt hi')]

theorem Live.expand_head (hl : P.Live) (hj : j ≤ k) (hr : P.top ≤ r) :
    (P.expand k).p (P.root+j*P.w) r = P.p P.root r := by
  have h := hl.lt
  rw [hl.expand, drop_p (by rw [hl.pump_n]; have := Nat.mul_le_mul_right P.w hj; omega),
    hl.pump_old h hj, hl.pump_head j r hr]

theorem Live.expand_link (hl : P.Live) (hj : j+1 ≤ k) (hr : r < P.top) :
    (P.expand k).p (P.root+(j+1)*P.w) r = move P.root (j*P.w) (P.p P.n r) := by
  have h := hl.lt
  rw [hl.expand, drop_p (by rw [hl.pump_n]; have := Nat.mul_le_mul_right P.w hj; omega),
    hl.pump_old h hj, hl.pump_link _ _ hr]

theorem Live.expand_seam (hl : P.Live) (hk : 0 < k) (r : Nat) :
    (P.expand k).p P.n r = P.seam r := by
  have hp := hl.wpos
  have hw := Nat.mul_le_mul_right P.w hk
  rw [Nat.one_mul] at hw
  rw [hl.expand, drop_p (by rw [hl.pump_n]; omega)]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pump_add, Table.pump_old (by rw [hl.pump_n, Nat.one_mul]; omega)]
  exact hl.turn_seam _

theorem Live.expand_add (hl : P.Live) (a b : Nat) :
    (P.pump a).expand b = P.expand (a+b) := by
  rw [(hl.pump _).expand, hl.expand, pump_add]

theorem drop_le (P : Table h) (k : Nat) : P.n-1 ≤ (P.expand k).n := by
  by_cases hl : P.Live
  · rw [hl.expand_n]; omega
  rw [inert hl, drop_n]; omega

theorem expand_pre (P : Table h) (hj : j ≤ k) : Pre (P.expand j) (P.expand k) := by
  by_cases hl : P.Live
  · constructor
    · rw [hl.expand_n, hl.expand_n]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
    intro i hi r
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [hl.expand, drop_n] at hi
    have hpos := (hl.pump j).npos
    rw [← hl.expand_add, expand_old (by omega : i < (P.pump j).n),
      hl.expand, drop_p (by omega : i < (P.pump j).n)]
  rw [inert hl, inert hl]
  exact Pre.refl _

def Step (A B : Table h) : Prop := 0 < B.n ∧ ∃ k, A = B.expand k

theorem expand_step (hn : 0 < P.n) (k : Nat) : Step (P.expand k) P := ⟨hn,k,rfl⟩

theorem drop_step (hn : 0 < P.n) : Step P.drop P := ⟨hn,0,(P.expand_zero).symm⟩

/-- The first seam, truncated to the original width, is the T move. -/
def lower (P : Table h) := (P.expand 1).take P.n

theorem Live.lower_n (hl : P.Live) : P.lower.n = P.n := by
  rw [lower, take_n, hl.expand_n, Nat.one_mul]
  have := hl.wpos
  omega

theorem lower_old (hi : i < P.n) (r : Nat) : P.lower.p i r = P.p i r := by
  rw [lower, (P.expand 1).take_p (by omega : i ≤ P.n), expand_old hi]

theorem Live.lower_last (hl : P.Live) (r : Nat) : P.lower.p P.n r = P.seam r := by
  rw [lower, (P.expand 1).take_p (Nat.le_refl _), hl.expand_seam (by omega)]

theorem Live.lower_pre (_hl : P.Live) (hk : 0 < k) : Pre P.lower (P.expand k) :=
  Pre.trans ((P.expand 1).take_pre _) (expand_pre _ hk)

end Table
end BM
