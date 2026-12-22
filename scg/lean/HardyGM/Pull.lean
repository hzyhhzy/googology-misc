import HardyGM.Border

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S}
    {Φ : Frame S} {Γ : GM19.Painting S} {K : GM19.Drawing S} {n : ℕ}

/-- Uniformity over components is required when a single feature is used
    throughout an arbitrary family of coloured paintings. -/
def SheetBound (ψ : Y → S) (n : ℕ) :=
  ∀ A : Set S, A.Finite → (ψ ⁻¹' A).Finite ∧ (ψ ⁻¹' A).ncard ≤ A.ncard*n

omit [TopologicalSpace S] [T2Space S] [T2Space Y] in
theorem CopyBound.uniform (C : CopyBound ψ n) (W : Set Y) :
    SheetBound (ψ ∘ (Subtype.val : W → Y)) n :=
  fun _ h => C.component W h

omit [TopologicalSpace S] [TopologicalSpace Y] [T2Space S] [T2Space Y] in
theorem SheetBound.union (g : SheetBound ψ n) {A B : Set S} (a : A.Finite) (b : B.Finite) :
    (ψ ⁻¹' (A ∪ B)).ncard ≤ (A.ncard+B.ncard)*n :=
  (g _ (a.union b)).2.trans (Nat.mul_le_mul_right _ (ncard_union_le _ _))

omit [TopologicalSpace Y] [T2Space S] [T2Space Y] in
theorem frame_marks (g : SheetBound ψ n) :
    (pullFrameV Φ K ψ).ncard ≤ (Φ.V.ncard+K.V.ncard)*n :=
  g.union Φ.finite_V K.finite_V

omit [T2Space Y] in
theorem border_marks (g : SheetBound ψ n) (d : FrameData Φ Γ K ψ) :
    (pullV Γ K ψ ∩ bd Y).ncard ≤ (Γ.E.ncard+K.V.ncard)*n := by
  have hf : (Γ.V ∩ bd S).Finite := Γ.finite_V.inter_of_left _
  have hs : pullV Γ K ψ ∩ bd Y ⊆ ψ ⁻¹' ((Γ.V ∩ bd S) ∪ K.V) := by
    rintro y ⟨hy,hb⟩
    rcases hy with h|h
    · rcases d.pull.frag.maps_bd ⟨y,hb,rfl⟩ with b|b
      · exact .inl ⟨h,b⟩
      · exact .inr (d.pull.inter ⟨Γ.V_subset h,b⟩).2
    · exact .inr h
  have hn := (g _ (hf.union K.finite_V)).1
  exact (ncard_le_ncard hs hn).trans ((g.union hf K.finite_V).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (border_count d.pull.surface d.fits) _)))

theorem pulled_edges (g : SheetBound ψ n) (d : FrameData Φ Γ K ψ) :
    (arcComponentsIn (pullU Γ ψ \ pullV Γ K ψ)).ncard ≤
      (Γ.E.ncard+K.V.ncard)*n + Γ.E.ncard := by
  rw [d.pull.arcComponentsIn_eq, pullPieces]
  refine (ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [arcs_count d.pull.frag.isSurface d.pull.finite_pullV d.pull.two]
    exact border_marks g d
  · have hs : liftPieces Γ ψ ⊆ preimage ψ '' Γ.E := by
      rintro _ ⟨e,he,-,-,rfl⟩
      exact ⟨e,he,rfl⟩
    exact (ncard_le_ncard hs (Γ.finite_edges.image _)).trans (ncard_image_le Γ.finite_edges)

end Rates.Features
end
end SCG.Hardy
