import HardyGM.Lift

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {φ : Z → S} {ψ : Y → S} {F : Set S}

variable {m : ℕ} {b : Fin m → 𝕀 → S} {inner : Fin m → Prop}
    {Φ : Frame S} {K : GM19.Drawing S} {ξ η : Fin m → ℝ → Z}

/-- One finite label suffices to distinguish all sheets of ψ, even at corners.
    No arbitrary bound on the finite fibers of ψ occurs in this statement. -/
structure CopyBound (ψ : Y → S) (n : ℕ) : Prop where
  finite : Finite (ConnectedComponents Y)
  count : Nat.card (ConnectedComponents Y) ≤ n
  copies : ∃ (J : Type) (_ : Finite J), Nat.card J ≤ n ∧
    ∃ f : Y → J, ∀ u v, ψ u = ψ v → f u = f v → u = v

omit [TopologicalSpace S] [T2Space S] [T2Space Y] in
theorem CopyBound.mono {n n' : ℕ} (C : CopyBound ψ n) (hn : n ≤ n') : CopyBound ψ n' := by
  obtain ⟨J,hj,h,hs⟩ := C.copies
  exact ⟨C.finite, C.count.trans hn, J,hj,h.trans hn,hs⟩

omit [TopologicalSpace S] [T2Space S] [T2Space Y] in
theorem CopyBound.preimage {n : ℕ} (C : CopyBound ψ n) {A : Set S} (ha : A.Finite) :
    (ψ ⁻¹' A).Finite ∧ (ψ ⁻¹' A).ncard ≤ A.ncard*n := by
  obtain ⟨J,hj,h,f,hf⟩ := C.copies
  let : Finite A := ha
  let g : (ψ ⁻¹' A) → A × J := fun y => (⟨ψ y.1,y.2⟩, f y.1)
  have hg : Injective g := by
    intro y y' h
    have h' := Prod.mk.inj h
    exact Subtype.ext (hf _ _ (congrArg Subtype.val h'.1) h'.2)
  refine ⟨Finite.of_injective g hg, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective _ hg).trans (by
    rw [Nat.card_prod]
    exact Nat.mul_le_mul_left _ h)

omit [TopologicalSpace S] [T2Space S] [T2Space Y] in
theorem CopyBound.component {n : ℕ} (C : CopyBound ψ n) (W : Set Y) {A : Set S} (ha : A.Finite) :
    ((ψ ∘ (Subtype.val : W → Y)) ⁻¹' A).Finite ∧
    ((ψ ∘ (Subtype.val : W → Y)) ⁻¹' A).ncard ≤ A.ncard*n := by
  obtain ⟨h,b⟩ := C.preimage ha
  exact ⟨h.preimage (f := (Subtype.val : W → Y)) Subtype.val_injective.injOn,
    (ncard_le_ncard_of_injOn Subtype.val (fun _ x => x) Subtype.val_injective.injOn h).trans b⟩

end Rates.Features
end
end SCG.Hardy
