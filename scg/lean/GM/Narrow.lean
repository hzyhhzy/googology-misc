import GM.BareBound
import GraphMinor.GM20.Section8b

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

def compare (Γ : I → GM20.Painting S) (φ : I → Set S → Ω) (i j : I) :=
  ∃ (v : S → Set S) (e : Set S → Set S), GM20.IsLinearInflation (Γ i) (Γ j) v e ∧
    ∀ a ∈ (Γ i).C, φ i a ≤ φ j (e a)

theorem naturals (v : Visible b0 P) : Paid b0 (allOf P ℕ) (· ≤ ·) :=
  (Paid.finite v (allOf P Unit) Eq (fun _ => rfl)).bag Fin (fun _ _ => ())
    (fun _ _ _ _ => trivial) (by
      intro _ _ _ _ _ f h _
      simpa using Fintype.card_le_of_injective f h)

open GM20.Thin
-- Adapted from GraphMinor/GM20/Section8b.lean (theorem_8_1_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

/-- GM XX (8.1), using the rank bound for narrow paintings. -/
theorem narrow [WellQuasiOrderedLE Ω] (hS : IsSurface S) (hc : ConnectedSpace S)
    (y : Paid vast Y (· ≤ ·)) (Γ : I → GM20.Painting S) (φ : I → Set S → Ω)
    (u : ∀ s i, D.on s i → ∀ e ∈ (Γ i).C, Y.on s (φ i e))
    (l : ∀ i, (Γ i).IsThreeConnected) : Paid vast D (compare Γ φ) := by
  have : T2Space S := hS.2.1
  choose L hL using fun i => exists_chordData (Γ i)
  let p i := (Γ i).C.Nonempty
  apply Paid.casesOf p
  · let Γ' (i : Subtype p) := GM20.Thin.painting (Γ i.val) (L i.val) (hL i.val)
    let φ' (i : Subtype p) (e : Set S) := φ i.val (back (Γ i.val) (L i.val) e)
    have z : Paid vast (D.cut p) (Paint.Bare.compare Γ' φ') := by
      refine Paint.Bare.bound hS hc y _ _ ?_
        (fun i => isInternallyThreeConnected hS (hL _) (l _) i.property)
      intro s i m e a
      change e ∈ (GM20.Thin.painting (Γ i.val) _ _).E at a
      rw [painting_E] at a
      obtain ⟨c,g,rfl⟩ := a
      unfold φ'
      rw [back_τ (hL i.val) g]
      exact u _ _ m _ g
    apply z.rename (f := id) (fun _ _ h => h)
    rintro s i j _ _ ⟨v,e,o,g⟩
    refine ⟨v,_,isLinearInflation_of_narrow (hL _) (hL _) o,fun c hc => ?_⟩
    have h := g (τ (L i.val) c) (by unfold Γ'; rw [painting_E]; exact ⟨_,hc,rfl⟩)
    unfold φ' id at h
    rw [back_τ (hL i.val) hc] at h
    exact h
  have : Nonempty S := hc.toNonempty
  apply (naturals y.vis).rename (f := fun i => (Γ i.val).N.ncard) (fun _ _ _ => trivial)
  intro s i j _ _ a
  have m := Set.not_nonempty_iff_eq_empty.mp i.property
  obtain ⟨v,r⟩ := isLinearInflation_of_empty m (Set.not_nonempty_iff_eq_empty.mp j.property) a
  exact ⟨v,id,r,fun _ h => False.elim (m ▸ h : _ ∈ (∅ : Set (Set S)))⟩

#print axioms narrow

end Halls

end
end SCG.GMT
