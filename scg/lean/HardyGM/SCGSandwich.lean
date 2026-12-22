import HardyGM.SCGZero

namespace SCG.GMT
open SCG.Hardy
open scoped Classical
noncomputable section

theorem finite_at_zero (k : ℕ) : FGH.finite k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

/-- Both strict comparisons, with one fixed subscript, including n = 0. -/
theorem scg_strict_bounds :
    ∃ k, (∀ n, hardy n < lengthSSCG (FGH.finite k n)) ∧
      (∀ m ≥ 1, lengthSCG m < hardy (FGH.finite k m)) := by
  obtain ⟨i,g⟩ := scg_fixed_fgh
  have t : Tame (pulse i) := (Tame.phase i).of_le (fun n => pulse.mono i (Nat.le_succ n))
  obtain ⟨j,u,v⟩ := t.both (((Tame.const 4).mul t).add (Tame.const 5))
  refine ⟨j+1,?_,?_⟩
  · intro n
    rcases Nat.eq_zero_or_pos n with e|p
    · rw [e,finite_at_zero,hardy_zero]
      exact sscg_two 1
    let m := FGH.finite i n
    have a : hardy n ≤ lengthSCG m := le_trans (g n p m le_rfl).2.1 (g n p m le_rfl).2.2
    have b : 4*m+5 ≤ FGH.finite (j+1) n := (v n).trans (pulse.next j p)
    have c : 4*lengthSCG m ≤ lengthSSCG (FGH.finite (j+1) n) :=
      (@multi_le wf_subcubic m).trans (@sscg_mono wf_subcubic _ _ b)
    have w : 2 ≤ lengthSCG m := (sscg_two m).trans (@simple_le wf_subcubic m)
    omega
  · intro m p
    have a := (g m p _ ((u m).trans (pulse.next j p))).1.2
    change _ < hardy (pulse (j+1) m)
    omega

theorem scg_sandwich :
    ∃ k, ∀ n,
      hardy n < lengthSSCG (FGH.finite k n) ∧
      lengthSSCG (FGH.finite k n) ≤ lengthSCG (FGH.finite k n) ∧
      lengthSCG (FGH.finite k n) < hardy (FGH.finite k (FGH.finite k n)) := by
  obtain ⟨k,a,b⟩ := scg_strict_bounds
  exact ⟨k,fun n => ⟨a n,@simple_le wf_subcubic _,
    b _ (Nat.succ_le_of_lt ((Nat.zero_le n).trans_lt (pulse.above k n)))⟩⟩

#print axioms finite_at_zero
#print axioms scg_strict_bounds
#print axioms scg_sandwich

end
end SCG.GMT
