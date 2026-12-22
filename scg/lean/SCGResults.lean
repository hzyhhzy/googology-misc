import GM.OrderType
import HardyGM.SCGSquare

/-! The maximal order types and the two graph functions, with the native
BM4 fundamental sequences. See GM.Exact.answer for the literal array. -/

namespace SCG.GMT
open Maximum Buchholz FGH
open scoped Cardinal Ordinal

/-- Mutual domination on positive inputs, with one fixed finite level
of the fast-growing hierarchy as the input change in both directions. -/
def SameGrowth (f g : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∀ n ≥ 1, f n < g (finite k n) ∧ g n < f (finite k n)

theorem both_growth : SameGrowth lengthSCG alpha ∧ SameGrowth lengthSSCG alpha := by
  obtain ⟨k, lower, upper⟩ := fgh_strict_bounds
  have le (n : ℕ) : lengthSSCG n ≤ lengthSCG n := @Hardy.simple_le wf_subcubic n
  have upper' (n : ℕ) (hn : 1 ≤ n) : lengthSCG n < alpha (finite k n) :=
    (Nat.le_add_left ..).trans_lt (upper n hn)
  exact ⟨⟨k, fun n hn => ⟨upper' n hn, (lower n).trans_le (le _)⟩⟩,
    ⟨k, fun n hn => ⟨(le n).trans_lt (upper' n hn), lower n⟩⟩⟩

/-- Both maxima are attained. The graph ranks, the strict initial
segment of the BM4 matrix, and the simultaneous collapse agree. -/
theorem results :
    IsGreatest (extensions subcubic) scgOrdinal ∧
    IsGreatest (extensions simple) sscgOrdinal ∧
    scgOrdinal = sscgOrdinal ∧ sscgOrdinal = Ordinal.type earlier ∧
    Ordinal.type earlier =
      psi ↑(0 : ℕ) ((Cardinal.aleph ω).ord * ((Cardinal.aleph 3).ord + 1)) ∧
    SameGrowth lengthSCG alpha ∧ SameGrowth lengthSSCG alpha := by
  obtain ⟨a, b, c, d, e⟩ := maximal_answer
  exact ⟨a, b, c, d, e, both_growth⟩

end SCG.GMT

#print axioms SCG.GMT.results
#print axioms SCG.GMT.answer
#print axioms SCG.GMT.maximal_answer
#print axioms SCG.GMT.scg_cuts
#print axioms SCG.Upper.candidate_epsilon
#print axioms SCG.GMT.both_growth
#print axioms SCG.Hardy.Native.zero
#print axioms SCG.Hardy.Native.succ
#print axioms SCG.Hardy.Native.lim
#print axioms SCG.Hardy.Native.endpoint_array
#print axioms SCG.Hardy.Native.step_array
#print axioms SCG.GMT.FGH.finite_level
#print axioms SCG.GMT.fgh_strict_bounds
#print axioms SCG.GMT.fgh_sandwich
#print axioms SCG.GMT.fgh_three
#print axioms SCG.GMT.fgh_four
#print axioms SCG.GMT.fgh_square
#print axioms SCG.GMT.fgh_sqrt_bounds
#print axioms SCG.GMT.fgh_two
#print axioms SCG.GMT.fgh_twenty
#print axioms SCG.GMT.scg_sandwich
