import GM.SameParcel
import GraphMinor.GM19.Section10t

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
-- Adapted from GraphMinor/GM19/FreeShape.lean (exists_class_free).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

open GraphMinor.GM10

def freeAt (cap : IsCappedSurface S Shat) (n : ℕ) (Kc : GM19.Drawing S) (D : TangleDatum cap χ) :=
  n + 1 ≤ D.ord ∧ ∃ Δ Z K, IsFreeData D n Δ Z K ∧ FeatureEquiv χ.Φ Kc K

theorem free_place [Nonempty α] (ph : Phase m cap f) (v : Visible b0 Q) (hd : χ.IsDisjoint)
    (hcl : IsPaintingClass χ A) (n : ℕ) {Kc : GM19.Drawing S}
    (hg : ∃ (D : TangleDatum cap χ) (Δ Z : Set Shat), IsFreeData D n Δ Z Kc) :
    Repair b0 hd ((T.pull f).accepted A) (n+1) (freeAt cap n Kc) := by
  have hS := χ.isSurface
  let a₀ : α := Classical.arbitrary α
  have : ConnectedSpace S := χ.connected
  have hT := cap.isClosedSurface
  obtain ⟨D₀, Δ₀, Z₀, hp⟩ := hg
  have hKne : Kc.V ⊆ ⋃ e ∈ arcComponentsIn (Kc.U \ Kc.V), closure e := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := hp.feature.no_isolated_vertices v hv
    exact mem_biUnion he hve.1
  obtain ⟨𝓞, 𝓛, h𝓞, h𝓛, hO, hL, hU⟩ := hp.pieces
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsheet, -⟩ := exists_pullData_of_shape hS D₀.P.fits hp.inter hp.lines hKne h𝓞 h𝓛 hO hL hU
  obtain ⟨B, hB, hmem⟩ := all_parcels (T.pull f) (K := Kc) hY (ψ := ψ) 2 (FreeGood χ.Φ Kc Shat ψ) (fun _ X ↦ X.P ∈ A)
    (fun y l h ↦ by
      rcases h.2.2 with h₃ | ⟨h₁, h₂, h₄, h₅⟩
      · exact fewer_parcel ph v hp.feature hcl hp.lines hY hψ hsheet y l 2 a₀ h.1 h₃ h.2.1
      · exact same_parcel ph v hd hp.feature hcl hp.lines hY hψ hsheet y l 2 a₀ h₁ h₂ h₄ h₅ h.2.1)
  refine ⟨_, hB.moves, ?_⟩
  rintro s D ⟨hmem𝒮,d⟩ ⟨hord,Δ,Z,K,hK,α,hα,hαU,hαV⟩
  obtain ⟨y, hy, hgood⟩ := free_fragment hS (cap.ofHomeo α) (hK.shape.ofHomeo α hα hαU hαV) hY hψ
  have hfin : (Kc.V ∩ α ⁻¹' D.P.Γ.V).Finite := Kc.finite_V.subset inter_subset_left
  let Q : ColouredPainting χ := D.P.image α.symm hα.symm
  have hQ : IsColouredImage α.symm D.P Q := ColouredPainting.isImage_image _ _ _
  have I : IsColouredImage α Q D.P := hQ.symm
  have hclΔ := closure_compl_eq_compl_discInt hT hK.disc
  have hrange : range (fun x : connectedComponent y ↦ ψ x.1) = α ⁻¹' ⋂ p ∈ discPairs cap {Δ}, Prod.snd p := by
    have : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
      ext z
      simp
    rw [this, hy, iInter_discPairs]
    ext x
    have hint : cap.emb (α x) ∈ discInt Z ↔ cap.emb (α x) ∈ discInt Δ := by
      have := Set.ext_iff.1 hK.int_eq (α x)
      simpa using this
    simp only [mem_compl_iff, mem_iInter, mem_singleton_iff, forall_eq, mem_preimage, hclΔ]
    exact not_congr hint
  have hinter : Q.Γ.U ∩ Kc.U ⊆ Q.Γ.V ∩ Kc.V := by
    rintro x ⟨hx₁, hx₂⟩
    rw [hQ.U] at hx₁
    obtain ⟨y', hy', rfl⟩ := hx₁
    have hyK : y' ∈ K.U := by
      rw [← hαU]
      exact ⟨_, hx₂, α.apply_symm_apply y'⟩
    obtain ⟨h₁, h₂⟩ := hK.inter ⟨hy', hyK⟩
    refine ⟨?_, ?_⟩
    · rw [hQ.V]
      exact mem_image_of_mem _ h₁
    · rw [← hαV] at h₂
      obtain ⟨z, hz, rfl⟩ := h₂
      rwa [α.symm_apply_apply]
  have hl : ∀ v, v ∈ hfin.toFinset.toList ↔ v ∈ Kc.V ∩ Q.Γ.V := fun v ↦ by
    rw [Finset.mem_toList, hfin.mem_toFinset, hQ.V]
    refine ⟨fun h ↦ ⟨h.1, _, h.2, α.symm_apply_apply v⟩, ?_⟩
    rintro ⟨h₁, u, hu, rfl⟩
    exact ⟨h₁, by simpa using hu⟩
  have hr : ∀ v, v ∈ Kc.U → v ∈ range (fun x : connectedComponent y ↦ ψ x.1) := fun v hv ↦ by
    rw [hrange]
    have hvK : α v ∈ K.U := hαU ▸ mem_image_of_mem _ hv
    rw [mem_preimage, iInter_discPairs]
    exact mem_iInter₂.2 fun Δ' hΔ' ↦ (mem_singleton_iff.1 hΔ') ▸ hK.outer _ hvK
  have hπ : ∀ p ∈ discPairs cap {Δ}, ∀ v ∈ D.P.Γ.V, v ∈ p.1 → v ∈ p.2 → α.symm v ∈ Kc.U := by
    rintro _ ⟨Δ', hΔ', rfl⟩ v hv h₁ h₂
    obtain rfl := mem_singleton_iff.1 hΔ'
    have := hK.roots v hv h₁ h₂
    rw [← hαU] at this
    obtain ⟨z, hz, rfl⟩ := this
    rwa [α.symm_apply_apply]
  have hm : (discPairs cap {Δ}).ncard ≤ 2 := le_trans (ncard_image_le (finite_singleton _)) (by simp)
  have hanc : IsAnchored Q.Γ Kc := hK.anchored.image hαU I.V
  obtain ⟨X, hXP, hX, hXim⟩ := hK.family.exists_place (K := Kc) hd hα I hrange hinter hanc hl hr hπ hm
  have hX𝒮 : X.P ∈ A := hXP ▸ hcl.image_mem _ hmem𝒮 _ _ hα.symm hQ
  refine ⟨hK.family.location, hK.family.isolates hS (by omega) hord, X, hmem s y _ X hgood ?_ hX hX𝒮 (d.image hα.symm hXim.coloured.symm), α, hXim⟩
  exact fun v hv ↦ ((hl v).1 hv).1


theorem free_repair [Nonempty α] (ph : Phase m cap f) (v : Visible b0 Q) (hd : χ.IsDisjoint)
    (hcl : IsPaintingClass χ A) (n : ℕ) :
    Repair b0 hd ((T.pull f).accepted A) (n+1) (freedomFlaw (cap := cap) n) := by
  refine group_flaws (8*n)
    (fun K => ∃ (D : TangleDatum cap χ) (Δ Z : Set Shat), IsFreeData D n Δ Z K)
    (freeAt cap n) (fun _ h => free_place ph v hd hcl n h) ?_
  intro D hfl
  obtain ⟨Δ,Z,K,hK⟩ := GM19.freedomFlaw D hfl
  have h₁ := hfl.1
  have h₂ : D.rep ≤ D.ord := (tangleRep_spec D.rad D.ord D.𝒯).1
  exact ⟨K,hK.feature,hK.size,⟨D,Δ,Z,hK⟩,fun _ i => ⟨by omega,Δ,Z,K,hK,i⟩⟩

#print axioms free_repair

end Paint

end
end SCG.GMT
