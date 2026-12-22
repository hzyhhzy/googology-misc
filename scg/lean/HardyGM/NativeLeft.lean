import HardyGM.NativeQuartic
import HardyGM.SCGZero
import Mathlib.Data.Nat.Sqrt

namespace SCG.GMT
open SCG.Hardy
open scoped Classical
noncomputable section

namespace FGH

/-- The BMS fast-growing hierarchy evaluated at Endpoint.matrix. -/
abbrev alpha := Native.endpoint

/-- Natural-number division and subtraction, with truncation at zero. -/
def lowerInput (m : ℕ) := (m.sqrt.sqrt / 66) - 42

theorem fourth_root (m : ℕ) : m.sqrt.sqrt^4 ≤ m := by
  rw [show 4 = 2*2 by rfl,pow_mul]
  exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) _).trans (Nat.sqrt_le' _)

theorem finite_level (k n : ℕ) : Native.fast (Native.finiteIndex k) n = finite k n :=
  congrFun (Native.finite_eq k) n

end FGH

theorem fgh_quartic (n m : ℕ) (h : (66*(n+42))^4 ≤ m) :
    FGH.alpha n < lengthSSCG m := by
  obtain ⟨t,a,b⟩ := Native.lower_bound n m h
  exact b.trans_le (@sscg_max wf_subcubic m t a)

theorem fgh_root (m : ℕ) : FGH.alpha (FGH.lowerInput m) < lengthSSCG m := by
  by_cases e : FGH.lowerInput m = 0
  · rw [e,FGH.alpha,Native.endpoint_zero]
    exact sscg_two m
  have w : 66*(FGH.lowerInput m+42) ≤ m.sqrt.sqrt := by
    unfold FGH.lowerInput at *
    omega
  exact fgh_quartic _ _ ((Nat.pow_le_pow_left w 4).trans (FGH.fourth_root m))

#print axioms FGH.finite_level
#print axioms fgh_quartic
#print axioms fgh_root

end
end SCG.GMT
