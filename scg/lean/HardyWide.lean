import HardyPulse
import HardyStretch

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F
variable {x y a b t : F} {s k r n : ℕ} {i : Idx}

def bump : ℕ → F → F
  | 0, x => x
  | k+1,x => next (bump k x)

def waitUnit (s : ℕ) := one lo (bump s nil)

theorem bump_strict (s : ℕ) : StrictMono (bump s) := by
  induction s with
  | zero => exact fun _ _ h => h
  | succ _ ih => exact next_strict.comp ih

theorem bump_count (s : ℕ) (x : F) : (bump s x).count = x.count+s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [bump,next,count_cat,ih];rfl

theorem bump_phys (s : ℕ) (h : Physical x) : Physical (bump s x) := by
  induction s with
  | zero => exact h
  | succ _ ih => exact next_phys ih

theorem bump_box (s : ℕ) (h : Physical x) (v : F.Box 0 x) : F.Box 0 (bump s x) := by
  induction s with
  | zero => exact v
  | succ s ih => exact next_box (bump_phys s h) ih

theorem wait_phys (s : ℕ) : Physical (waitUnit s) := norm_one.mpr
  ⟨bump_box s norm_nil (box_nil 0),bump_phys s norm_nil⟩

theorem margin (s : ℕ) (x : F) : bump s nil < bump (s+1) x :=
  (next_lt _).trans_le ((bump_strict (s+1)).monotone nil_le)

theorem pay_many (a : F) (g : ℕ → ℕ)
    (w : ∀ x, Rooted (x ++ one lo a) → ∀ n, value (x ++ one lo a) n = value x (g n))
    (h : Rooted (x ++ tiles lo a r)) (n : ℕ) :
    value (x ++ tiles lo a r) n = value x (repeatFrom g r n) := by
  induction r generalizing n with
  | zero => simp [repeatFrom]
  | succ r ih =>
    rw [repeat_last] at h ⊢
    rw [w _ h,ih (prefix_root h)]
    rfl

theorem pay_unit (s : ℕ) (x : F) (h : Rooted (x ++ waitUnit s)) (n : ℕ) :
    value (x ++ waitUnit s) n = value x (pulse s n) := by
  induction s generalizing n x with
  | zero => exact value_one h n
  | succ s ih =>
    have a := horiz x (bump s nil)
    change Rooted (x ++ one lo (bump s nil ++ leaf 0)) at h
    change value (x ++ one lo (bump s nil ++ leaf 0)) n = _
    rw [value_lim h a,pay_many _ _ ih (a.rooted h n)]
    rfl

def wide (s : ℕ) : F → F
  | nil => nil
  | node i a t => node i (bump (s+1) a) (wide s t)

theorem wide_count (s : ℕ) (x : F) : (wide s x).count ≤ (s+2)*x.count := by
  induction x with
  | nil => simp [wide]
  | node i a t _ ih =>
    rw [wide,count_node,count_node,bump_count]
    have h := Nat.le_mul_of_pos_left a.count (by omega : 0 < s+2)
    simp only [Nat.mul_add, Nat.mul_one]
    omega

theorem wide_space (s : ℕ) (h : x < y) : wide s x ++ waitUnit s < wide s y := by
  induction x generalizing y with
  | nil =>
    have q : nil < y := h
    cases y with
    | nil => exact (lt_irrefl _ q).elim
    | node i b u =>
      rcases (zero_idx_le i).lt_or_eq with l|l
      · exact lt_idx l
      subst i
      exact lt_arg (margin ..)
  | node i a t _ ih =>
    cases y with
    | nil => exact (not_lt_nil h).elim
    | node j b u =>
      rcases node_lt_iff.mp h with l|⟨rfl,l|⟨rfl,l⟩⟩
      · exact lt_idx l
      · exact lt_arg (bump_strict _ l)
      exact node_lt_node_same.mpr (ih l)

theorem wide_strict (s : ℕ) : StrictMono (wide s) :=
  fun _ _ h => le_cat.trans_lt (wide_space s h)

theorem wide_under (s : ℕ) (v : Under (one i a) t) :
    Under (one i (bump (s+1) a)) (wide s t) := by
  induction t with
  | nil => exact all_nil
  | node j b t _ ih => exact ⟨(wide_strict s).monotone v.1,ih v.2⟩

theorem wide_root (s : ℕ) (h : Rooted x) : Rooted (wide s x) := by
  induction x with
  | nil => exact h
  | node i a t _ ih =>
    obtain rfl : i = lo := le_antisymm h.2.1 (zero_idx_le _)
    have g := ih ⟨h.1.rest,h.2.2⟩
    exact ⟨⟨bump_box _ h.1.args h.1.box,bump_phys _ h.1.args,wide_under _ h.1.under,g.1⟩,
      le_rfl,g.2⟩

theorem wide_room (s : ℕ) (h : Rooted x) : Rooted (wide s x ++ waitUnit s) := by
  refine ⟨(wide_root s h).1.cat (wait_phys s) ?_,
    all_cat.mpr ⟨(wide_root s h).2,all_one.mpr le_rfl⟩⟩
  induction x with
  | nil => exact all_nil
  | node i a t _ ih =>
    obtain rfl : i = lo := le_antisymm h.2.1 (zero_idx_le _)
    exact ⟨all_one.mpr (one_le_one.mpr (margin ..).le),ih ⟨h.1.rest,h.2.2⟩⟩

theorem wide_size (s : ℕ) (x : F) : (wide s x ++ waitUnit s).count ≤ (s+2)*x.count+(s+1) := by
  rw [count_cat,waitUnit,count_one,bump_count,count_nil,zero_add]
  exact Nat.add_le_add_right (wide_count s x) _

#print axioms wide_room
#print axioms pay_unit

end
end SCG.Hardy
