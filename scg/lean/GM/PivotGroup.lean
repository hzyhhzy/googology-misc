import GM.PivotCut
import GM.PivotMoved
import GM.GroupFlaws
import GM.Parcel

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

namespace Pivot
variable {rot : Pivot χ.Ω3}

variable {T : Palette P χ} {m : Account T d} {f : Base P Q}
  {A : Set (ColouredPainting χ)} [T2Space S]
  {K H U : GM19.Drawing S} {g : S ≃ₜ S} {n : ℕ}

variable [T2Space Shat] {hd : χ.IsDisjoint}
  {F : Family P (ColouredPainting χ)} {test : TangleDatum cap χ → Prop}
open Topology GM11


-- Adapted from GraphMinor/GM19/Section10f.lean (exists_class_cut_on).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

open Topology

theorem all_parcels (T : Palette P χ) {Y : Type} [TopologicalSpace Y]
    [T2Space Y] (hY : IsSurface Y) {ψ : Y → S} (m : ℕ) (g : Set Y → Prop)
    (q : Set Y → Place χ → Prop)
    (hw : ∀ (y : Y) (l : List S), g (connectedComponent y) →
      Good rot b0 (Slice.parcel T K (fun x : connectedComponent y ↦ ψ x.1) l m (q (connectedComponent y)))) :
    ∃ B : Family P (Place χ), Good rot b0 B ∧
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

theorem collect [Finite I] (p : I → TangleDatum cap χ → Prop)
    (g : ∀ i, Repair rot b0 hd F θ (p i)) (h : ∀ D, test D → ∃ i, p i D) :
    Repair rot b0 hd F θ test := by
  choose W e r using g
  refine ⟨join W,Good.join e,?_⟩
  intro s D d a
  obtain ⟨i,b⟩ := h D a
  obtain ⟨M,k,u⟩ := r i s D d b
  exact ⟨M,k,i,u⟩

theorem group_flaws (n : ℕ) (q : GM19.Drawing S → Prop)
    (r : GM19.Drawing S → TangleDatum cap χ → Prop)
    (g : ∀ K, q K → Repair rot b0 hd F θ (r K))
    (w : ∀ D, test D → ∃ K, IsFeature χ.Φ K ∧ K.V.ncard + K.E.ncard ≤ n ∧ q K ∧
      ∀ H, FeatureEquiv χ.Φ H K → r H D) : Repair rot b0 hd F θ test := by
  obtain ⟨U,e,z⟩ := GM19.theorem_5_2_proof S χ.isSurface χ.connected χ.Φ n
  have : Finite U := e.to_subtype
  let J := {u : U // ∃ K, q K ∧ FeatureEquiv χ.Φ u.val K}
  refine collect (I := J) (fun i => r i.property.choose)
    (fun i => g _ i.property.choose_spec.1) ?_
  intro D h
  obtain ⟨K,k,m,p,a⟩ := w _ h
  obtain ⟨H,t,b⟩ := z K k m
  let i : J := ⟨⟨H,t⟩,K,p,b⟩
  exact ⟨i,a _ (common i.property.choose_spec.2 b)⟩

#print axioms group_flaws
#print axioms all_parcels

end Pivot

end Paint

end
end SCG.GMT
