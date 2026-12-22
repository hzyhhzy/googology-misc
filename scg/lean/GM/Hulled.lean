import GM.Narrow
import GraphMinor.GM20.Section9hProved

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

/-- A quantitative version of GM XX's well-behaved classes. -/
def Behaves (b0 : Charge) (𝓕 : Set (UnlabeledPatchwork α β)) :=
  ∀ {j : ℕ} {P : Frame j} {Ω I : Type} [Preorder Ω] [WellQuasiOrderedLE Ω]
    {Y : Family P Ω} {D : Family P I},
    Paid b0 Y (· ≤ ·) → ∀ G : I → Patchwork Ω α β,
      (∀ s i, D.on s i → uses Y s (G i)) →
      (∀ s i, D.on s i → ∃ g ∈ 𝓕, GM20.IsCompletionOf g (G i)) →
        Paid b0 D (Grove.sim G)

def labels (Y : Family P Ω) (K : ℕ) : Family P (LabelOrder Ω K) :=
  Y.sum (Y.pair (allOf P (GM20.Discrete (CellCode K))))

theorem labels_paid (y : Paid b0 Y (· ≤ ·)) (K : ℕ) :
    Paid b0 (labels Y K) (· ≤ ·) := by
  have : Finite (GM20.Discrete (CellCode K)) := (inferInstance : Finite (CellCode K))
  have a := y.sum (y.product (Paid.finite y.vis (allOf P (GM20.Discrete (CellCode K))) Eq
    (fun _ => rfl)))
  apply a.rename (f := fun x => x) (fun _ _ u => u)
  rintro _ _ _ _ _ (g|g)
  · exact DisjointUnionLE.inl g
  exact DisjointUnionLE.inr g

theorem ψ_on (A : Side X F H) (u : uses Y s H) {c : Set X.S} (h : c ∈ A.Γ.C) :
    (labels Y K).on s (A.ψ K c) := by
  have m := u _ (A.h.cell_bijOn.mapsTo h)
  by_cases j : GM20.Painting.IsBorder c
  · rw [A.ψ_border _ j]
    exact ⟨m,trivial⟩
  rw [A.ψ_internal _ j]
  exact m

theorem sides [WellQuasiOrderedLE Ω] (y : Paid vast Y (· ≤ ·))
    (A : ∀ i, Side X F (G i)) (u : ∀ s i, D.on s i → uses Y s (G i))
    {r : ℕ} (h : ∀ Θ ∈ cuffs X.S, X.ρ Θ ≤ r) : Paid vast D (Grove.sim G) := by
  have := wqo_labelOrder (inferInstance : WellQuasiOrderedLE Ω) (2*r+2)
  have a := narrow (D := D) X.isSurface X.connected (labels_paid y (2*r+2))
    (fun i => (A i).Γ) (fun i => (A i).ψ (2*r+2))
    (fun _ i m _ k => ψ_on (A i) (u _ i m) k) (fun i => (A i).three_connected)
  apply a.rename (f := id) (fun _ _ h => h)
  rintro s i j _ _ ⟨v,e,g,l⟩
  exact InflationHyp.simulated ⟨g,l,by omega,(A i).bounded h,(A j).bounded h⟩

-- Adapted from GraphMinor/GM20/Section9hProved.lean (theorem_9_1_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem hulled (X : GradedSurface) :
    Behaves vast {P : UnlabeledPatchwork α β | IsHulled X P} := by
  intro j P Ω I _ _ Y D y G u a
  obtain ⟨-, hfin, harc⟩ := cuff_statement.{0} X.S X.isSurface
  have hF : ∀ Θ ∈ cuffs X.S, Nonempty (Circle ≃ₜ Θ) := fun Θ hΘ => harc Θ hΘ
  let F : CuffParam X.S := fun Θ hΘ => (hF Θ hΘ).some
  obtain ⟨r, hr⟩ := (hfin.image X.ρ).bddAbove
  have hr' : ∀ Θ ∈ cuffs X.S, X.ρ Θ ≤ r := fun Θ hΘ => hr ⟨Θ, hΘ, rfl⟩
  let p (i : I) := ∃ s, D.on s i
  let A (i : Subtype p) : Side X F (G i.val) := by
    apply Nonempty.some
    obtain ⟨_,h,g⟩ := a i.property.choose i.val i.property.choose_spec
    exact exists_side X F h g
  apply Paid.fromCut p _ (fun s i d => ⟨s,d⟩)
  exact sides (G := fun i : Subtype p => G i.val) (D := D.cut p) y A
    (fun _ _ m => u _ _ m) hr'

#print axioms hulled

end Halls

end
end SCG.GMT
