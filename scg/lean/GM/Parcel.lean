import GM.GoodCuts
import GraphMinor.GM19.Section10f

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {f : Base P Q}
  {A : Set (ColouredPainting χ)} [T2Space S]
  {K H U : GM19.Drawing S} {g : S ≃ₜ S} {n : ℕ}
-- Adapted from GraphMinor/GM19/Section10f.lean (exists_class_cut_on).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

open Topology

theorem all_parcels (T : Palette P χ) {Y : Type} [TopologicalSpace Y]
    [T2Space Y] (hY : IsSurface Y) {ψ : Y → S} (m : ℕ) (g : Set Y → Prop)
    (q : Set Y → Place χ → Prop)
    (hw : ∀ (y : Y) (l : List S), g (connectedComponent y) →
      Good b0 (Slice.parcel T K (fun x : connectedComponent y ↦ ψ x.1) l m (q (connectedComponent y)))) :
    ∃ B : Family P (Place χ), Good b0 B ∧
      ∀ s (y : Y) (l : List S) (X : Place χ), g (connectedComponent y) →
        (∀ v ∈ l, v ∈ K.V) → IsCutPlace χ K (fun x : connectedComponent y ↦ ψ x.1) l m X →
        q (connectedComponent y) X → T.Allows s X.P → B.on s X := by
  classical
  have := finite_components hY
  let y₀ : ConnectedComponents Y → Y := fun c ↦ (ConnectedComponents.surjective_coe c).choose
  have hy₀ : ∀ c, (ConnectedComponents.mk (y₀ c) : ConnectedComponents Y) = c :=
    fun c ↦ (ConnectedComponents.surjective_coe c).choose_spec
  let ι := ConnectedComponents Y × ↥K.finite_V.toFinset.powerset
  let J := {i : ι // g (connectedComponent (y₀ i.1))}
  let R : J → Family P (Place χ) := fun i => Slice.parcel T K
    (fun x : connectedComponent (y₀ i.val.1) => ψ x.1) i.val.2.1.toList m
    (q (connectedComponent (y₀ i.val.1)))
  refine ⟨join R,Good.join (A := R) (fun i => hw _ _ i.property),?_⟩
  intro s y l X hs hl hX hQ a
  have heq : connectedComponent (y₀ (ConnectedComponents.mk y)) = connectedComponent y :=
    ConnectedComponents.coe_eq_coe.1 (hy₀ _)
  let W : Finset S := l.toFinset
  have hW : W ∈ K.finite_V.toFinset.powerset := by
    refine Finset.mem_powerset.2 fun v hv ↦ ?_
    exact K.finite_V.mem_toFinset.2 (hl v (List.mem_toFinset.1 hv))
  refine ⟨⟨(ConnectedComponents.mk y, ⟨W, hW⟩), heq.symm ▸ hs⟩, ?_, heq.symm ▸ hQ, a⟩
  · refine hX.congr ?_ fun v ↦ by simp [W]
    have h₁ : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
      ext z
      simp
    have h₂ : range (fun x : connectedComponent (y₀ (ConnectedComponents.mk y)) ↦ ψ x.1) =
        ψ '' connectedComponent (y₀ (ConnectedComponents.mk y)) := by
      ext z
      simp
    rw [h₁, h₂, heq]


#print axioms all_parcels

end Paint

end
end SCG.GMT
