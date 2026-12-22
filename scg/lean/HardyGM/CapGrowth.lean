import HardyGM.CapAmount
import HardyGM.MarginFive

namespace SCG.Hardy
open scoped Classical
noncomputable section

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint Upper Buchholz Costs Rates
namespace PaintCost
variable {F' Z : ℕ → Fare} {f g : ℕ → ℕ} {fixed : Bool} {n q : ℕ}

theorem span_mono : Monotone span := fun _ _ h => weight_le h h

theorem reach_mono : Monotone reach := by
  intro i j a
  have b := span_mono a
  have t := Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.mul_le_mul_left 2 a)
  exact max_le_max b (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left 3
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (2*4) t)) 5))
    (Nat.add_le_add a b)))

theorem face_mono (h : Monotone f) (k : Monotone g) : Monotone (faceCost f g) := by
  intro i j a
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (h (reach_mono a)) (k (span_mono a)))
    (Nat.mul_le_mul_left _ (barrier_mono a))) _) (Nat.succ_le_succ (span_mono a))

theorem still_mono (n : ℕ) : Monotone (stillCost n) := by
  induction n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n ih => exact face_mono ih (fun _ _ _ => le_rfl)

theorem moving_mono (n : ℕ) : Monotone (movingCost n) := by
  induction n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n ih => exact face_mono ih (still_mono _)

theorem still_le (n i : ℕ) : stillCost n i ≤ movingCost n i := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (ih _) (Nat.zero_le _)) _) _)

end PaintCost
open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.Surface GraphMinor.GM20
open SCG.GMT TreesOf Costs Set LargeCore Rates Flex
namespace Initial
variable {F : Fare} {p θ m k : ℕ} {T : Set GradedSurface}
  {G : ℕ → Fare} {J K W B H : ℕ → ℕ}

theorem second :
    ∃ P, Tame P ∧ FasterFree P ∧
      ∃ c, ∀ n, c ≤ n → ∀ p, shellThreshold p ≤ n → shellSurface p ≤ n →
        P p ≤ repeatFrom (pulse 2) c n := by
  obtain ⟨P,t,b,h⟩ := reduced PaintCost.small_elementary
  exact ⟨P,t,b,h.bounded⟩

theorem three :
    ∃ C, ∃ P, Tame P ∧ FasterFree P ∧ ∀ p,
      P p ≤ pulse 3 (max (shellThreshold p) (shellSurface p)+C) := by
  obtain ⟨P,t,b,u,v,h⟩ := reduced PaintCost.small_elementary
  obtain ⟨C,w⟩ := v.finish
  exact ⟨C,P,t,b,fun _ => (h _ _ (le_max_left ..) (le_max_right ..)).trans (w _)⟩

end Initial
#print axioms Initial.second
#print axioms Initial.three

end
end SCG.Hardy
