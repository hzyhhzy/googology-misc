import HardyGM.Discs
import GraphMinor.GM12.Bridge

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
/- Quantitative adaptation of GraphMinor, GM12/Bridge.lean.
   See ../GM/LICENSE-GraphMinor for attribution and licence. -/
open GraphMinor GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM12 GraphMinor.GM14
open Set Topology
variable {V : BoundFn} {a b c : ℕ}

/-- Transfer GM XII (3.2) to the boundary convention of GM XIX,
retaining the explicit threshold. See GraphMinor/GM12/Bridge.lean. -/
theorem explicitDiscs (hv : ∀ a b c k, GM07.vModel a b c k ≤ V a b c k)
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (h : IsClosedSurface S) (e : Nonempty (S ≃ₜ SurfaceModel a b 0))
    (t z : ℕ) (Δ : Fin t → Set S) (Γ : Surface.Drawing S)
    (ord : ℕ) (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (p : ℕ) (Z : Fin p → Set S)
    (disc : ∀ i, IsClosedDisc (Δ i) ∧ Γ.U ∩ Δ i = Γ.V ∩ subBd (Δ i))
    (apart : ∀ i j, i ≠ j → Disjoint (Δ i) (Δ j))
    (count : (⋃ i, Γ.V ∩ subBd (Δ i)).ncard ≤ z)
    (covers : (⋃ j, Z j) = (⋃ i, Γ.V ∩ subBd (Δ i)))
    (disj : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
    (feas : IsTopologicallyFeasible Δ Z)
    (large : theorem_3_2_bound V a b t z ≤ ord)
    (metric : HasTangleMetric Γ ord T d)
    (sep : ∀ i j, i ≠ j → ∀ r ∈ Γ.R, (r ∩ Δ i).Nonempty →
      ∀ s ∈ Γ.R, (s ∩ Δ j).Nonempty → theorem_3_2_bound V a b t z ≤ d r s)
    (free : ∀ i, IsFreeSet Γ.toHypergraph T ord (Γ.V ∩ subBd (Δ i))) :
    HasConnectingSubdrawings Γ (⋃ i, Γ.V ∩ subBd (Δ i)) Z := by
  have side (i) : subBd (Δ i) = discBd (Δ i) :=
    (GM11.subBd_eq_frontier _).trans (GM11.IsClosedDisc.frontier_eq_discBd h (disc i).1)
  have union : (⋃ i, Γ.V ∩ subBd (Δ i)) = discBoundaryVertices Γ Δ := by
    simp_rw [side]
    rfl
  rw [union] at count covers ⊢
  refine theorem_3_2_explicit V hv h e t z Δ Γ ord T d p Z ?_
    apart count covers disj feas large metric sep ?_
  · intro i
    rw [← side]
    exact disc i
  intro i
  rw [← side]
  exact free i

#print axioms explicitDiscs
end Rates

end
end SCG.Hardy
