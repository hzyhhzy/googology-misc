import HardyBatch

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

/-! An elementary majorant. The height is a constant independent of the input. -/
def tower : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => 2 ^ tower k n

namespace tower
variable {h k i j : ℕ}

@[simp] theorem zero (n) : tower 0 n = n := rfl
theorem succ (k n) : tower (k+1) n = 2^(tower k n) := rfl

theorem step (k n) : tower k n < tower (k+1) n := Nat.lt_two_pow_self

theorem height (p : h ≤ k) (n) : tower h n ≤ tower k n := by
  induction k, p using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (step k _).le

theorem rise (k) (p : i ≤ j) : tower k i ≤ tower k j := by
  induction k with
  | zero => exact p
  | succ k ih => exact Nat.pow_le_pow_right Nat.zero_lt_two ih

theorem id_le (k n) : n ≤ tower k n := height (Nat.zero_le k) n

theorem le_at (k n) : k ≤ tower k n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact ih.trans_lt (step ..)

theorem shift (k n) : tower k (n+1) ≤ 2^tower k n := by
  induction k with
  | zero => exact Nat.lt_two_pow_self
  | succ k ih => exact Nat.pow_le_pow_right Nat.zero_lt_two ih

theorem compose (h k n) : tower h (tower k n) = tower (k+h) n := by
  induction h with
  | zero => rfl
  | succ h ih => rw [succ,ih,Nat.add_succ,succ (k+h)]

end tower

def Elementary (f : ℕ → ℕ) : Prop := ∃ k, ∀ n, f n ≤ tower k n

namespace Elementary
variable {f g : ℕ → ℕ}

theorem var : Elementary (fun n => n) := ⟨0,fun _ => le_rfl⟩
theorem const (c : ℕ) : Elementary (fun _ => c) := ⟨c,fun _ => tower.le_at ..⟩
theorem of_le (h : Elementary f) (p : ∀ n, g n ≤ f n) : Elementary g := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun n => (p n).trans (hk n)⟩

theorem exp (h : Elementary f) : Elementary (fun n => 2^(f n)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1,fun n => Nat.pow_le_pow_right Nat.zero_lt_two (hk n)⟩

theorem add (h : Elementary f) (g' : Elementary g) : Elementary (fun n => f n + g n) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g'
  let k := max i j
  refine ⟨k+2,fun n => ?_⟩
  let v := tower k n
  have u : f n ≤ v := (hi n).trans (tower.height (le_max_left _ _) _)
  have w : g n ≤ v := (hj n).trans (tower.height (le_max_right _ _) _)
  have e : v < 2^v := Nat.lt_two_pow_self
  refine (show f n + g n ≤ 2^(v+1) from ?_).trans (Nat.pow_le_pow_right Nat.zero_lt_two e)
  rw [Nat.pow_succ]
  omega

theorem mul (h : Elementary f) (g' : Elementary g) : Elementary (fun n => f n * g n) := by
  refine (h.add g').exp.of_le fun n => ?_
  rw [Nat.pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le

theorem pow (h : Elementary f) (g' : Elementary g) : Elementary (fun n => f n ^ g n) := by
  refine (h.mul g').exp.of_le fun n => ?_
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem comp (h : Elementary f) (g' : Elementary g) : Elementary (fun n => f (g n)) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g'
  exact ⟨j+i,fun n => (hi _).trans ((tower.rise i (hj n)).trans_eq (tower.compose ..))⟩

end Elementary

#print axioms Elementary.pow
#print axioms tower.shift

end
end SCG.Hardy
