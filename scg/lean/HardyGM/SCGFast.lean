import HardyGM.SCGRescale

namespace SCG.GMT
open SCG.Hardy
open scoped Classical
noncomputable section

open FGH

theorem fgh_two_three_two : ∃ C, ∀ n,
    alpha n < lengthSSCG (finite 2 (n+C)) ∧
    lengthSSCG (finite 2 (n+C)) ≤ lengthSCG (finite 2 (n+C)) ∧
    lengthSCG (finite 2 (n+C)) < alpha (finite 3 (finite 2 (finite 2 (n+C)))) := by
  obtain ⟨c,u⟩ := fgh_right_three_two
  refine ⟨c+44,fun n => ?_⟩
  let t := n+(c+44)
  have a : c ≤ t ∧ 44 ≤ t ∧ n ≤ t := by unfold t;omega
  have b : (66*(n+42))^4 ≤ (66*(t+42))^4 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right a.2.2 _)) _
  have e := a.1.trans (pulse.above 2 t).le
  exact ⟨fgh_quartic _ _ (b.trans (Native.lower_two _ a.2.1)),@simple_le wf_subcubic _,
    (Nat.le_add_left ..).trans_lt (u _ _ e le_rfl _ le_rfl)⟩

/-- The level on both sides can be taken to be three, at the cost
of one more input unit on the far right. -/
theorem fgh_three : ∃ C, ∀ n,
    alpha n < lengthSSCG (finite 3 (n+C)) ∧
    lengthSSCG (finite 3 (n+C)) ≤ lengthSCG (finite 3 (n+C)) ∧
    lengthSCG (finite 3 (n+C)) < alpha (finite 3 (finite 3 (n+C+1))) := by
  obtain ⟨c,u⟩ := fgh_right_three_two
  refine ⟨c+1,fun n => ?_⟩
  have h := @sscg_mono wf_subcubic _ _ (pulse.mono 3 (show n+1 ≤ n+(c+1) by omega))
  have e := (show c ≤ n+(c+1) by omega).trans (pulse.above 3 _).le
  exact ⟨(fgh_left_three n).trans_le h,@simple_le wf_subcubic _,
    (Nat.le_add_left ..).trans_lt (u _ _ e le_rfl _ (pulse.mono 3 (extra _)))⟩

theorem fgh_right_four : ∃ C, ∀ n t, C ≤ t → n ≤ t → ∀ m ≥ finite 4 t,
    n+lengthSCG n < alpha m := by
  obtain ⟨c,u⟩ := fgh_right_three_two
  refine ⟨c+1,fun n t e h m w => u n t (by omega) h m ?_⟩
  exact (pulse.mono 3 (pulse.step 2 _)).trans ((pulse.twice 3 (by omega)).trans w)


#print axioms fgh_two_three_two
#print axioms fgh_three
#print axioms fgh_right_four

/-- The same argument change is used twice, including at zero. -/
theorem fgh_polynomial : ∃ d, ∀ n,
    let g := fun x => finite 3 (d*(x+1)^16)
    alpha n < lengthSSCG (g n) ∧ lengthSSCG (g n) ≤ lengthSCG (g n) ∧
      lengthSCG (g n) < alpha (g (g n)) := by
  obtain ⟨d,h⟩ := fgh_right
  refine ⟨d+1,fun n => ?_⟩
  have a : n+1 ≤ (d+1)*(n+1)^16 :=
    (Nat.le_pow (by decide : 0 < 16)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have b := @sscg_mono wf_subcubic _ _ (pulse.mono 3 a)
  exact ⟨(fgh_left_three n).trans_le b,@simple_le wf_subcubic _,
    (Nat.le_add_left ..).trans_lt (h _ _ (pulse.mono 3
      (Nat.mul_le_mul_right _ (Nat.le_succ d))))⟩

theorem fgh_four : ∃ C, ∀ n,
    alpha n < lengthSSCG (finite 4 (n+C)) ∧
    lengthSSCG (finite 4 (n+C)) ≤ lengthSCG (finite 4 (n+C)) ∧
    lengthSCG (finite 4 (n+C)) < alpha (finite 4 (finite 4 (n+C))) := by
  obtain ⟨c,u⟩ := fgh_right_four
  refine ⟨c+1,fun n => ?_⟩
  have h := @sscg_mono wf_subcubic _ _
    ((pulse.mono 3 (show n+1 ≤ n+(c+1) by omega)).trans (pulse.step ..))
  have e := (show c ≤ n+(c+1) by omega).trans (pulse.above 4 _).le
  exact ⟨(fgh_left_three n).trans_le h,@simple_le wf_subcubic _,
    (Nat.le_add_left ..).trans_lt (u _ _ e le_rfl _ le_rfl)⟩

/-- The unknown constant can instead be put entirely into the finite
subscript. The argument is then unchanged, even for n = 0. -/
theorem fgh_strict_bounds :
    ∃ k, (∀ n, alpha n < lengthSSCG (finite k n)) ∧
      (∀ n ≥ 1, n+lengthSCG n < alpha (finite k n)) := by
  obtain ⟨c,u⟩ := fgh_right_four
  let j := c+4
  have z : c ≤ j ∧ 4 ≤ j := by unfold j;omega
  refine ⟨j+1,?_,?_⟩
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl|p
    · rw [finite_at_zero,alpha,Native.endpoint_zero]
      exact sscg_two 1
    have a := (pulse.next 3 p).trans (pulse.height (by omega : 4 ≤ j+1) n)
    exact (fgh_left_three n).trans_le (@sscg_mono wf_subcubic _ _ a)
  · intro n p
    exact u n (pulse j n) (z.1.trans (pulse.le_at j p)) (pulse.above j n).le _
      ((pulse.height z.2 _).trans (pulse.twice j p))

theorem fgh_sandwich : ∃ k, ∀ n,
    alpha n < lengthSSCG (finite k n) ∧
    lengthSSCG (finite k n) ≤ lengthSCG (finite k n) ∧
    lengthSCG (finite k n) < alpha (finite k (finite k n)) := by
  obtain ⟨k,a,b⟩ := fgh_strict_bounds
  exact ⟨k,fun n => ⟨a n,@simple_le wf_subcubic _,
    (Nat.le_add_left ..).trans_lt
      (b _ (Nat.succ_le_of_lt ((Nat.zero_le n).trans_lt (pulse.above k n))))⟩⟩

#print axioms fgh_polynomial
#print axioms fgh_four
#print axioms fgh_strict_bounds
#print axioms fgh_sandwich

end
end SCG.GMT
