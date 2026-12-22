import HardyGM.Codes

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

abbrev choices (g : ℕ) {m : ℕ} (inner : Fin m → Prop) :=
  𝒫 (boundedCodes inner g (Nat.card (ArcIx inner)))

instance choices_fin {g m : ℕ} {inner : Fin m → Prop} : Finite (choices g inner) :=
  (finite_boundedCodes _ _).finite_subsets.to_subtype

abbrev Labels (Φ : Frame S) (g M : ℕ) : Type :=
  Σ m : Fin (M+1), Σ inner : Fin m.val → Prop,
    (Fin m.val → LineTag Φ) × Option (choices g inner)

omit [T2Space S] in
theorem labels_fin (Φ : Frame S) (g M : ℕ) : Finite (Labels Φ g M) := by
  have : Finite Φ.sides := Φ.finite_sides.to_subtype
  have : Finite Φ.V := Φ.finite_V.to_subtype
  unfold Labels LineTag
  infer_instance

def tagCap (v s : ℕ) := (s+1)*((v+1)*((v+1)*(2*2)))
def labelCap (v s g M : ℕ) :=
  (M+1)*(2^M*(tagCap v s ^ M * (2^pieceLimit g M + 1)))

omit [T2Space S] in
theorem tag_count (Φ : Frame S) :
    Nat.card (LineTag Φ) = tagCap Φ.V.ncard Φ.sides.ncard := by
  have : Finite Φ.sides := Φ.finite_sides.to_subtype
  have : Finite Φ.V := Φ.finite_V.to_subtype
  simp only [LineTag,Nat.card_prod,option_size,prop_size,Nat.card_coe_set_eq,tagCap]

omit [T2Space S] in
theorem label_count (Φ : Frame S) (g M : ℕ) :
    Nat.card (Labels Φ g M) ≤ labelCap Φ.V.ncard Φ.sides.ncard g M := by
  have : Finite Φ.sides := Φ.finite_sides.to_subtype
  have : Finite Φ.V := Φ.finite_V.to_subtype
  have : Finite (LineTag Φ) := by unfold LineTag;infer_instance
  let T := tagCap Φ.V.ncard Φ.sides.ncard ^ M * (2^pieceLimit g M + 1)
  have hn (m : Fin (M+1)) : m.val ≤ M := Nat.le_of_lt_succ m.isLt
  have bound (m : Fin (M+1)) (inner : Fin m.val → Prop) :
      Nat.card ((Fin m.val → LineTag Φ) × Option (choices g inner)) ≤ T := by
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,tag_count,option_size,Nat.card_coe_set_eq]
    rw [choices,ncard_powerset _ (finite_boundedCodes ..)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by unfold tagCap;positivity) (hn m))
      (Nat.succ_le_succ (Nat.pow_le_pow_right (by decide) (piece_count inner (hn m))))
  have small (m : Fin (M+1)) :
      Nat.card (Σ inner : Fin m.val → Prop, (Fin m.val → LineTag Φ) ×
        Option (choices g inner)) ≤ 2^M*T := by
    refine (sigma_le (bound m)).trans ?_
    rw [Nat.card_fun,prop_size,Nat.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hn m))
  exact (sigma_le small).trans (by rw [Nat.card_fin];exact le_rfl)

#print axioms label_count

end Rates.Features
end
end SCG.Hardy
