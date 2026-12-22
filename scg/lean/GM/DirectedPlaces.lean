import GM.DirectedCut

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

variable [T2Space Shat] {hd : χ.IsDisjoint}
  {F : Family P (ColouredPainting χ)} {test : TangleDatum cap χ → Prop}
open Topology GM11


namespace Critical

-- Adapted from GraphMinor/GM19/Section10g.lean (wellBehaved_S3).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
omit [T2Space Shat] in
theorem fewer_parcel (ph : Stage m cap f A) (v : Visible b0 Q)
    (hF : IsFeature χ.Φ K) (hcl : IsPaintingClass χ A)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (y : Y) (l : List S) (n : ℕ) (a₀ : α)
    (hhat : ∀ (Shat₁ : Type) [TopologicalSpace Shat₁], IsCappedSurface (connectedComponent y) Shat₁ → Nonempty (Shat₁ ≃ₜ Shat))
    (hc : numCuffs (connectedComponent y) < numCuffs S) (hO : IsOrientableSurface (connectedComponent y) → IsOrientableSurface S) :
    Good b0 (Slice.parcel (T.pull f) K (fun x : connectedComponent y ↦ ψ x.1) l n (fun X => X.P ∈ A)) := by
  have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
  have := χ.connected
  let z : connectedComponent y → S := fun x => ψ x.1
  let D : ∀ X : Place χ, IsCutPlace χ K z l n X → FrameData χ.Φ X.P.Γ K z :=
    fun X hX ↦ frameData_of_cut χ.isSurface X.P.fits hX.inter hlines hY hψ hsheet y
  refine Slice.good v a₀ hF
    (fun a b hab hoff ↦ Subtype.ext (hψ.2.2.1 hoff (fun h ↦ hoff (hab ▸ h)) hab)) D _ ?_
  intro X h flip _
  have hfrag := (D X h).pull.frag
  obtain ⟨Shat₁,t₁,⟨cap₁⟩⟩ := exists_cappedSurface _ _ hfrag.isSurface hfrag.connected rfl
  let M := {Y : Place χ // IsCutPlace χ K z l n Y ∧ Y.P ∈ A}
  have g := piece_together hcl χ.isSurface hF a₀ (D X h) (fun u : M => u.val.P)
    (fun u => u.property.2) (fun u => D u.val u.property.1) (fun u => u.property.1.anchored) flip hO
  exact ⟨_,fun Y k e => Set.mem_range_self (⟨Y,k,e⟩ : M),
    (ph.fewer (Slice.account m a₀ (D X h) hF flip) cap₁ (hhat _ cap₁).some hc g
      (orient ph.ori (D X h)) (slice ph.crit.some) (protect ph.guard (fun u : M => u.val.P)
      (fun u => u.property.2) (fun u => D u.val u.property.1) (fun u => u.property.1.anchored))).paid v⟩

-- Adapted from GraphMinor/GM19/FreeFrame.lean (wellBehaved_S4).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
omit [T2Space Shat] in
theorem same_parcel (ph : Stage m cap f A) (v : Visible b0 Q) (hd : χ.IsDisjoint)
    (hF : IsFeature χ.Φ K) (hcl : IsPaintingClass χ A)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (y : Y) (l : List S) (n : ℕ) (a₀ : α) (hhom : Nonempty (connectedComponent y ≃ₜ S))
    (hinj : InjOn ψ (connectedComponent y))
    (hconn : ∀ s ∈ χ.Φ.longSides, (s ∩ (ψ '' connectedComponent y)) \ K.U = ∅ ∨ IsPathConnected ((s ∩ (ψ '' connectedComponent y)) \ K.U))
    (hcount : (∃ s ∈ χ.Φ.longSides, s ∩ (ψ '' connectedComponent y) ⊆ K.U) ∨
      K.V.ncard < (χ.Φ.V ∩ ((ψ '' connectedComponent y)ᶜ ∪ K.U)).ncard)
    (hO : IsOrientableSurface (connectedComponent y) → IsOrientableSurface S) :
    Good b0 (Slice.parcel (T.pull f) K (fun x : connectedComponent y ↦ ψ x.1) l n (fun X => X.P ∈ A)) := by
  have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
  have := χ.connected
  let z : connectedComponent y → S := fun x => ψ x.1
  let D : ∀ X : Place χ, IsCutPlace χ K z l n X → FrameData χ.Φ X.P.Γ K z :=
    fun X hX ↦ frameData_of_cut χ.isSurface X.P.fits hX.inter hlines hY hψ hsheet y
  refine Slice.good v a₀ hF
    (fun a b hab hoff ↦ Subtype.ext (hψ.2.2.1 hoff (fun h ↦ hoff (hab ▸ h)) hab)) D _ ?_
  intro X h flip _
  have hr : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
    ext z
    simp
  have k := fragScheme_isRefinement (D X h) hF flip a₀ hhom
    (fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab)) (by rw [hr]; exact hconn) (by rw [hr]; exact hcount)
  obtain ⟨u,e⟩ := Slice.saved m hd (fragPainting (D X h) hF flip X.P (D X h) h.anchored) k
  let M := {Y : Place χ // IsCutPlace χ K z l n Y ∧ Y.P ∈ A}
  have g := piece_together hcl χ.isSurface hF a₀ (D X h) (fun u : M => u.val.P)
    (fun u => u.property.2) (fun u => D u.val u.property.1) (fun u => u.property.1.anchored) flip hO
  exact ⟨_,fun Y k e => Set.mem_range_self (⟨Y,k,e⟩ : M),
    (ph.homeo u hhom.some e g (slice ph.crit.some)
      (protect ph.guard (fun u : M => u.val.P)
      (fun u => u.property.2) (fun u => D u.val u.property.1) (fun u => u.property.1.anchored))).paid v⟩

omit [T2Space Shat] in
theorem side_parcel (ph : Stage m cap f A) (v : Visible b0 Q) (u : ∀ t, P.ext s t)
    (hF : IsFeature χ.Φ K) (hcl : IsPaintingClass χ A)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (y : Y) (l : List S) (n : ℕ) (a₀ : α) (hhom : Nonempty (connectedComponent y ≃ₜ S))
    (hinj : InjOn ψ (connectedComponent y))
    (hO : IsOrientableSurface (connectedComponent y) → IsOrientableSurface S) {side : Set S} (hside : side ∈ χ.Φ.longSides) {lab : Set (connectedComponent y) → Option α}
    (hnone : ∀ R, ¬ (fun x : connectedComponent y ↦ ψ x.1) '' R ⊆ side → lab R = none)
    (hsome : ∀ R ∈ arcComponentsIn (bd (connectedComponent y) \ pullFrameV χ.Φ K (fun x : connectedComponent y ↦ ψ x.1)), (fun x : connectedComponent y ↦ ψ x.1) '' R ⊆ side →
      ∃ w, (T.rim ⟨side,hside⟩).on s w ∧  lab R = some w)
    (hkeep : ∀ s ∈ χ.Φ.longSides, s ≠ side → (s ∩ (ψ '' connectedComponent y)) \ K.U = ∅ ∨ IsPathConnected ((s ∩ (ψ '' connectedComponent y)) \ K.U)) :
    Good b0 (Slice.parcel (T.pull f) K (fun x : connectedComponent y ↦ ψ x.1) l n (fun X => X.P ∈ A ∧
      Slice.missing side (fun x : connectedComponent y ↦ ψ x.1) lab X.P)) := by
  have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
  have := χ.connected
  let z : connectedComponent y → S := fun x => ψ x.1
  let D : ∀ X : Place χ, IsCutPlace χ K z l n X → FrameData χ.Φ X.P.Γ K z :=
    fun X hX ↦ frameData_of_cut χ.isSurface X.P.fits hX.inter hlines hY hψ hsheet y
  refine Slice.good v a₀ hF
    (fun a b hab hoff ↦ Subtype.ext (hψ.2.2.1 hoff (fun h ↦ hoff (hab ▸ h)) hab)) D _ ?_
  intro X h flip _
  have hr : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
    ext z
    simp
  obtain ⟨w,e⟩ := Slice.smaller m a₀ (D X h) hF flip u
    (fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab)) hside
    (fun _ i n => by rw [hr]; exact hkeep _ i n) hsome
  let M := {Y : Place χ // IsCutPlace χ K z l n Y ∧ Y.P ∈ A ∧ Slice.missing side z lab Y.P}
  have g := piece_together hcl χ.isSurface hF a₀ (D X h) (fun u : M => u.val.P)
    (fun u => u.property.2.1) (fun u => D u.val u.property.1) (fun u => u.property.1.anchored) flip hO
  have r := (ph.homeo w hhom.some (Or.inl e) g (short ph.crit.some)
    (protect ph.guard (fun u : M => u.val.P)
      (fun u => u.property.2.1) (fun u => D u.val u.property.1) (fun u => u.property.1.anchored))).paid v
  let B := Set.range (fun i : M =>
    fragPainting (a₀ := a₀) (D X h) hF flip i.val.P (D i.val i.property.1) i.property.1.anchored)
  refine ⟨B,?_,r.sub ?_⟩
  · exact fun Y k p => Set.mem_range_self (⟨Y,k,p⟩ : M)
  rintro s _ ⟨⟨Y,rfl⟩,c⟩
  exact ⟨Set.mem_range_self Y,Slice.skip (T := T.pull f) hside hnone
    Y.property.2.2 (D Y.val Y.property.1) Y.property.1.anchored c⟩

#print axioms side_parcel

end Critical

end Paint

end
end SCG.GMT
