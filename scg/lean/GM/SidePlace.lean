import GM.SideParcel
import GraphMinor.GM19.Section11g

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
-- Adapted from GraphMinor/GM19/Section11g.lean (exists_class_side).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

open GraphMinor.GM10

def sideAt (cap : IsCappedSurface S Shat) (side : Set S) (N : ℕ) (ω : List α)
    (Kc : GM19.Drawing S) (D : TangleDatum cap χ) :=
  N ≤ D.ord ∧ ∃ 𝓓 Z K, IsSideData D side N ω 𝓓 Z K ∧ FeatureEquiv χ.Φ Kc K

theorem side_place [Nonempty α] (ph : Phase m cap f) (v : Visible b0 Q) (hd : χ.IsDisjoint)
    (hcl : IsPaintingClass χ A) (N : ℕ) (root : ∀ t, P.ext s t)
    {side : Set S} (hside : side ∈ χ.Φ.longSides) {ω : List α}
    (hωE : ∀ w ∈ ω, (T.rim ⟨side,hside⟩).on s w) (hpos : 0 < N) {Kc : GM19.Drawing S}
    (hg : ∃ (D : TangleDatum cap χ) (𝓓 : Set (Set Shat)) (Z : Set Shat), IsSideData D side N ω 𝓓 Z Kc) :
    Repair b0 hd ((T.pull f).accepted A) N (sideAt cap side N ω Kc) := by
  have hS := χ.isSurface
  let a₀ : α := Classical.arbitrary α
  have : ConnectedSpace S := χ.connected
  have hT := cap.isClosedSurface
  obtain ⟨D₀, 𝓓₀, Z₀, hp⟩ := hg
  have hKne : Kc.V ⊆ ⋃ e ∈ arcComponentsIn (Kc.U \ Kc.V), closure e := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := hp.feature.no_isolated_vertices v hv
    exact mem_biUnion he hve.1
  obtain ⟨𝓞, 𝓛, h𝓞, h𝓛, hO, hL, hU⟩ := hp.pieces
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsheet, -⟩ := exists_pullData_of_shape hS D₀.P.fits hp.inter hp.lines hKne h𝓞 h𝓛 hO hL hU
  have hFD := fun y ↦ frameData_of_cut hS D₀.P.fits hp.inter hp.lines hY hψ hsheet y
  have hfinite : ∀ y, (sidesOver χ Kc ψ side (connectedComponent y)).Finite := fun y ↦
    (finite_arcComponentsIn_bd (hFD y).pull.frag.isSurface (hFD y).finite_pullFrameV (hFD y).two).subset fun _ h ↦ h.1
  let Q : Set Y → Place χ → Prop := fun c X ↦ ∃ lab, IsSideLabelling χ Kc ψ side ω c lab ∧ X.P ∈ A ∧
    ∀ R w, lab R = some w → ∀ e ∈ X.P.Γ.E, e ⊆ (fun x : c ↦ ψ x.1) '' R → ¬ (χ.ΩS side).le w (X.P.φ e)
  obtain ⟨B, hB, hmem⟩ := all_parcels (T.pull f) (K := Kc) hY (ψ := ψ) (ω.length + 1) (fun c ↦ OuterGood χ.Φ side Kc ψ c) Q
    (fun y l h ↦ by
      have := (finite_isSideLabelling (χ := χ) (K := Kc) (ψ := ψ) (side := side) ω (hfinite y)).to_subtype
      let C : {lab | IsSideLabelling χ Kc ψ side ω (connectedComponent y) lab} → Family _ (Place χ) :=
        fun lab ↦ Slice.parcel (T.pull f) Kc (fun x : connectedComponent y ↦ ψ x.1) l (ω.length+1)
          (fun X => X.P ∈ A ∧ Slice.missing side (fun x : connectedComponent y ↦ ψ x.1) lab.val X.P)
      have h₀ : ∀ lab, Good b0 (C lab) := fun lab ↦
        side_parcel ph v root hp.feature hcl hp.lines hY hψ hsheet y l (ω.length+1) a₀
          h.2.1 h.2.2.1 h.1 hside (lab := lab.1)
          (fun R hn ↦ (lab.2 R).2 fun hR ↦ hn hR.2) (fun R hR hsub ↦ by
            obtain ⟨w, hw, he⟩ := (lab.2 R).1 ⟨hR, hsub⟩
            exact ⟨w, hωE w hw, he⟩) h.2.2.2
      refine (Good.join h₀).sub ?_
      rintro _ X ⟨hX,⟨lab,hlab,hm,hcol⟩,u⟩
      exact ⟨⟨lab,hlab⟩,hX,⟨hm,hcol⟩,u⟩)
  refine ⟨_, hB.moves, ?_⟩
  rintro r D ⟨hmem𝒮,d⟩ ⟨hord,𝓓,Z,K,hK,aH,haH,haHU,haHV⟩
  obtain ⟨y, hy, hgood⟩ := outer_fragment hS (cap.ofHomeo aH) (hK.shape.ofHomeo aH haH haHU) hY hψ
  have hfin : (Kc.V ∩ aH ⁻¹' D.P.Γ.V).Finite := Kc.finite_V.subset inter_subset_left
  let Q' : ColouredPainting χ := D.P.image aH.symm haH.symm
  have hQ : IsColouredImage aH.symm D.P Q' := ColouredPainting.isImage_image _ _ _
  have I : IsColouredImage aH Q' D.P := hQ.symm
  have hrange : range (fun x : connectedComponent y ↦ ψ x.1) = aH ⁻¹' ⋂ p ∈ discPairs cap 𝓓, Prod.snd p := by
    have : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
      ext z
      simp
    rw [this, hy, iInter_discPairs]
    ext x
    have hint : cap.emb (aH x) ∈ discInt Z ↔ ∃ Δ ∈ 𝓓, cap.emb (aH x) ∈ discInt Δ := by
      have := Set.ext_iff.1 hK.int_eq (aH x)
      simpa using this
    have hcl' : ∀ Δ ∈ 𝓓, (cap.emb (aH x) ∈ closure Δᶜ ↔ cap.emb (aH x) ∉ discInt Δ) := fun Δ hΔ ↦ by
      rw [closure_compl_eq_compl_discInt hT (hK.discs Δ hΔ)]
      rfl
    simp only [mem_compl_iff, mem_iInter, mem_preimage]
    change ¬ cap.emb (aH x) ∈ discInt Z ↔ _
    rw [hint]
    constructor
    · exact fun h Δ hΔ ↦ (hcl' Δ hΔ).2 fun hi ↦ h ⟨Δ, hΔ, hi⟩
    · rintro h ⟨Δ, hΔ, hi⟩
      exact (hcl' Δ hΔ).1 (h Δ hΔ) hi
  have hinter : Q'.Γ.U ∩ Kc.U ⊆ Q'.Γ.V ∩ Kc.V := by
    rintro x ⟨hx₁, hx₂⟩
    rw [hQ.U] at hx₁
    obtain ⟨y', hy', rfl⟩ := hx₁
    have hyK : y' ∈ K.U := by
      rw [← haHU]
      exact ⟨_, hx₂, aH.apply_symm_apply y'⟩
    obtain ⟨h₁, h₂⟩ := hK.inter ⟨hy', hyK⟩
    refine ⟨?_, ?_⟩
    · rw [hQ.V]
      exact mem_image_of_mem _ h₁
    · rw [← haHV] at h₂
      obtain ⟨z, hz, rfl⟩ := h₂
      rwa [aH.symm_apply_apply]
  have hl : ∀ v, v ∈ hfin.toFinset.toList ↔ v ∈ Kc.V ∩ Q'.Γ.V := fun v ↦ by
    rw [Finset.mem_toList, hfin.mem_toFinset, hQ.V]
    refine ⟨fun h ↦ ⟨h.1, _, h.2, aH.symm_apply_apply v⟩, ?_⟩
    rintro ⟨h₁, u, hu, rfl⟩
    exact ⟨h₁, by simpa using hu⟩
  have hr : ∀ v, v ∈ Kc.U → v ∈ range (fun x : connectedComponent y ↦ ψ x.1) := fun v hv ↦ by
    rw [hrange]
    have hvK : aH v ∈ K.U := haHU ▸ mem_image_of_mem _ hv
    rw [mem_preimage, iInter_discPairs]
    exact mem_iInter₂.2 fun Δ' hΔ' ↦ hK.outer _ hvK Δ' hΔ'
  have hπ : ∀ p ∈ discPairs cap 𝓓, ∀ v ∈ D.P.Γ.V, v ∈ p.1 → v ∈ p.2 → aH.symm v ∈ Kc.U := by
    rintro _ ⟨Δ', hΔ', rfl⟩ v hv h₁ h₂
    have := hK.roots Δ' hΔ' v hv h₁ h₂
    rw [← haHU] at this
    obtain ⟨z, hz, rfl⟩ := this
    rwa [aH.symm_apply_apply]
  have hm : (discPairs cap 𝓓).ncard ≤ ω.length + 1 := (ncard_image_le hK.finite).trans hK.card
  have hanc : IsAnchored Q'.Γ Kc := hK.anchored.image haHU I.V
  obtain ⟨X, hXP, hX, hXim⟩ := hK.family.exists_place (K := Kc) hd haH I hrange hinter hanc hl hr hπ hm
  have hX𝒮 : X.P ∈ A := hXP ▸ hcl.image_mem _ hmem𝒮 _ _ haH.symm hQ
  set ψc : connectedComponent y → S := fun x ↦ ψ x.1 with hψc
  have hψcc : Continuous ψc := hψ.1.comp continuous_subtype_val
  have haHside : ∀ {x}, x ∈ side → aH x ∈ side := fun {x} hx ↦ by
    have := haH.preserve_sides side hside.1
    exact this ▸ mem_image_of_mem aH hx
  have hchoose : ∀ R : Set (connectedComponent y), ∃ o : Option α, (R ∈ sidesOver χ Kc ψ side (connectedComponent y) → ∃ w ∈ ω, o = some w ∧ ∀ e ∈ D.P.Γ.E, e ⊆ aH '' (ψc '' R) → ¬ (χ.ΩS side).le w (D.P.φ e)) ∧
      (R ∉ sidesOver χ Kc ψ side (connectedComponent y) → o = none) := fun R ↦ by
    by_cases hR : R ∈ sidesOver χ Kc ψ side (connectedComponent y)
    · have hconn : IsPreconnected (aH '' (ψc '' R)) := (hR.1.2.2.1.isConnected.isPreconnected.image _ hψcc.continuousOn).image _ aH.continuous.continuousOn
      have hsubB : aH '' (ψc '' R) ⊆ side \ (cap.emb ⁻¹' discInt Z ∪ K.U) := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hxside : ψc x ∈ side := hR.2 (mem_image_of_mem _ hx)
        refine ⟨haHside hxside, ?_⟩
        rintro (hi | hk)
        · have hmr : ψ x.1 ∈ ψ '' connectedComponent y := mem_image_of_mem _ x.2
          rw [hy] at hmr
          exact hmr hi
        · rw [← haHU] at hk
          obtain ⟨z, hz, he⟩ := hk
          obtain rfl := aH.injective he
          have hb : ψc x ∈ bd S := (hside.1.2.1 hxside).1
          exact (hR.1.2.1 hx).2 (Or.inr ((hFD y).K_bd ⟨hz, hb⟩))
      obtain ⟨h, hh, hall⟩ := hK.omits _ hsubB hconn
      exact ⟨some ω[h], fun _ ↦ ⟨ω[h], List.getElem_mem hh, rfl, hall⟩, fun hn ↦ absurd hR hn⟩
    · exact ⟨none, fun h ↦ absurd h hR, fun _ ↦ rfl⟩
  choose lab hlab using hchoose
  have hQc : Q (connectedComponent y) X := by
    refine ⟨lab, fun R ↦ ⟨fun hR ↦ ?_, (hlab R).2⟩, hX𝒮, fun R w hw e he hsub ↦ ?_⟩
    · obtain ⟨w, hw, he, -⟩ := (hlab R).1 hR
      exact ⟨w, hw, he⟩
    · have hR : R ∈ sidesOver χ Kc ψ side (connectedComponent y) := by
        by_contra hn
        rw [(hlab R).2 hn] at hw
        exact absurd hw (by simp)
      obtain ⟨w', -, hw', hall⟩ := (hlab R).1 hR
      obtain rfl : w = w' := by
        rw [hw'] at hw
        exact (Option.some.inj hw).symm
      rw [hXP] at he ⊢
      have heE : e ∈ (D.P.Γ.push aH.symm).E := he
      rw [push_E] at heE
      obtain ⟨c, hc, rfl⟩ := heE
      rw [hQ.φ c hc]
      refine hall c hc fun z hz ↦ ?_
      exact ⟨aH.symm z, hsub (mem_image_of_mem _ hz), aH.apply_symm_apply z⟩
  refine ⟨hK.family.location, hK.family.isolates hS hpos hord, X, hmem r y _ X hgood ?_ hX hQc (d.image haH.symm hXim.coloured.symm), aH, hXim⟩
  exact fun v hv ↦ ((hl v).1 hv).1


#print axioms side_place

theorem side_repair [Nonempty α] (ph : Phase m cap f) (v : Visible b0 Q) (hd : χ.IsDisjoint)
    (hcl : IsPaintingClass χ A) (anchor : Anchor T x) (n : ℕ) (hn : 4 ≤ n)
    {side : Set S} (hside : side ∈ χ.Φ.longSides) {ω : List α} (p : IsBorderLabels x side ω) :
    Repair b0 hd ((T.pull f).accepted A) ((ω.length+1)*n)
      (sideFlaw (cap := cap) side n ω) := by
  have hS := χ.isSurface
  have : ConnectedSpace S := χ.connected
  obtain ⟨s,a,u⟩ := anchor
  have w := Slice.used a hside p
  have hω := p.1
  set N := (ω.length + 1) * n with hN
  have hpos : 0 < N := by positivity
  refine group_flaws (8*N)
    (fun K => ∃ (D : TangleDatum cap χ) (𝓓 : Set (Set Shat)) (Z : Set Shat),
      IsSideData D side N ω 𝓓 Z K) (sideAt cap side N ω)
    (fun _ h => side_place ph v hd hcl N u hside w hpos h) ?_
  intro D hfl
  have h3 := D.P.fits.internally_three_connected
  obtain ⟨r, Θ, ℱ, X, hflaw, hsm, hlink, hmin⟩ := TangleDatum.exists_side_flaw hS h3 hside hn hω hfl
  obtain ⟨𝓓, Z, K, hK⟩ := X.exists_side_data hS hfl.2.1 rfl hpos hflaw hsm hlink hmin hω
  have h₁ := X.rep_gt
  have h₂ : D.rep ≤ D.ord := (tangleRep_spec D.rad D.ord D.𝒯).1
  exact ⟨K,hK.feature,hK.size,⟨D,𝓓,Z,hK⟩,fun _ i => ⟨by omega,𝓓,Z,K,hK,i⟩⟩

#print axioms side_repair

end Paint

end
end SCG.GMT
