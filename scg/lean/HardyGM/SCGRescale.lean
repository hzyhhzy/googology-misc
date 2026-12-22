import HardyGM.SCGNativeBounds

namespace SCG.GMT
open SCG.Hardy
open scoped Classical
noncomputable section

open FGH

namespace FGH

theorem poly_double (n : ℕ) (p : 128 ≤ n) : (n+1)^17 ≤ 2*n^17 := by
  have h : 128*(n+1) ≤ 129*n := by omega
  have t := Nat.pow_le_pow_left h 17
  rw [Nat.mul_pow,Nat.mul_pow 129] at t
  omega

theorem poly_exp (n : ℕ) (p : 128 ≤ n) : n^17 ≤ (2:ℕ)^n := by
  induction n, p using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [Nat.pow_succ 2]
    exact (poly_double n h).trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 2 ih)

theorem poly_le {d n t : ℕ} (u : n ≤ t) (b : d*2^16 ≤ t) (p : 1 ≤ t) :
    d*(n+1)^16 ≤ t^17 := by
  have h : n+1 ≤ 2*t := by omega
  apply le_trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_left h 16))
  rw [Nat.mul_pow,← Nat.mul_assoc,Nat.pow_succ t 16,Nat.mul_comm (t^16)]
  exact Nat.mul_le_mul_right _ b

/-- One small increase of the third-level input pays for an extra
application of the second-level function at its output. -/
theorem extra (n : ℕ) : finite 2 (finite 3 n) ≤ finite 3 (n+1) := by
  change pulse 2 (repeatFrom (pulse 2) (n+1) n) ≤ repeatFrom (pulse 2) (n+1+1) (n+1)
  rw [← repeatFrom.last (pulse 2)]
  exact repeatFrom.grow (pulse.mono _) (Nat.le_succ n) _

theorem third_quartic (n : ℕ) (p : 2 ≤ n) : (66*(n+42))^4 ≤ finite 3 n := by
  let t := pulse 2 (pulse 2 n)
  have h : 44 ≤ t := by
    have a : 23 ≤ pulse 2 2 := by have l := Native.pulse_two 2; omega
    have b : 44 ≤ pulse 2 23 := by have l := Native.pulse_two 23; omega
    exact b.trans (pulse.mono _ (a.trans (pulse.mono _ p)))
  have v : n ≤ t := (pulse.above 2 n).le.trans (pulse.above ..).le
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 66 (Nat.add_le_add_right v 42)) 4).trans
    ((Native.lower_two t h).trans (repeatFrom.long (pulse.above 2)
      (Nat.succ_le_succ p) n))

end FGH

theorem fgh_left_three (n : ℕ) : alpha n < lengthSSCG (finite 3 (n+1)) := by
  rcases Nat.eq_zero_or_pos n with e|p
  · rw [e,alpha,Native.endpoint_zero]
    exact sscg_two _
  exact fgh_quartic _ _ ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 66
    (Nat.add_le_add_right (Nat.le_succ n) 42)) 4).trans
    (third_quartic (n+1) (Nat.succ_le_succ p)))

theorem fgh_right_seventeen :
    ∃ C, ∀ n t, C ≤ t → n ≤ t → ∀ m ≥ finite 3 (t^17), n+lengthSCG n < alpha m := by
  obtain ⟨d,h⟩ := fgh_right
  exact ⟨d*2^16+1,fun n t e u m r => h n m
    ((pulse.mono 3 (poly_le (d := d) u (Nat.le_of_succ_le e) (Nat.succ_le_of_lt (Nat.zero_lt_of_lt e)))).trans r)⟩

theorem fgh_right_three_two :
    ∃ C, ∀ n t, C ≤ t → n ≤ t → ∀ m ≥ finite 3 (finite 2 t), n+lengthSCG n < alpha m := by
  obtain ⟨c,h⟩ := fgh_right_seventeen
  exact ⟨max c 128,fun n t e u m r => h n t (by omega) u m
    ((pulse.mono 3 ((poly_exp t (by omega)).trans (pulse.exp le_rfl t))).trans r)⟩

#print axioms fgh_left_three
#print axioms fgh_right_seventeen
#print axioms fgh_right_three_two

end
end SCG.GMT
