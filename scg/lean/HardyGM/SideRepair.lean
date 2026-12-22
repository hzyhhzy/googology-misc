import HardyGM.SideStep

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice Set
variable [T2Space S] [T2Space Shat] {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

open GraphMinor.GM10
variable {B : ℕ} {ω : Set S → List α}
  {test : TangleDatum cap χ → Prop}

variable {mask : Set S → Prop}

open Rates
variable {a₀ b₀ c₀ : ℕ} {triples : Bool} {y : ColouredPainting χ}
  {U' : Fare} {C₀ : Roster P (ColouredPainting χ)}

variable {A₁ A₂ : Amplifier} {F' Z : ℕ → Fare}
  {τ : StepRate} {W W' : Load} {ν : ℕ}

variable {W₀ W₁ : Type} [TopologicalSpace W₀] [T2Space W₀] [TopologicalSpace W₁]
  {ψ : W₀ → S} {U'' : Roster P (Place χ)}

variable {l : List S} {Γ : GM19.Painting S} {hf : IsFeature χ.Φ K}
  {d₀ : FrameData χ.Φ Γ K ψ} {q₀ : ColouredPainting χ → Prop}

variable {Kc : GM19.Drawing S}
open GMT.Paint.Pivot

variable {side : Set S} {ω' : List α} {c' : Set W₀}
  {lab : Set W₀ → Option α}
-- Adapted from GraphMinor/GM19/Section11g.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

set_option maxHeartbeats 1200000 in
theorem side_place [Nonempty α] (cl : stable C) (hd : χ.IsDisjoint)
    (N : ℕ) {side : Set S} (hside : side ∈ χ.Φ.longSides) {ω : List α}
    (ih : SideCuts rot C M u₀ F k (sheets χ.Φ.V.ncard k) side ω)
    (hv : χ.Φ.V.ncard ≤ k) (hw : ω.length ≤ k)
    (hpos : 0 < N) (p : Kc.V.ncard+Kc.E.ncard ≤ k)
    (hg : ∃ (D : TangleDatum cap χ) (𝓓 : Set (Set Shat)) (Z : Set Shat), IsSideData D side N ω 𝓓 Z Kc) :
    Repair rot (kept C) hd M u₀ (borderFee F k (sheets χ.Φ.V.ncard k)) N (sideAt cap side N ω Kc) := by
  have hS := χ.isSurface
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
  let Q : Set Y → Place χ → Prop := fun c X ↦ ∃ lab, IsSideLabelling χ Kc ψ side ω c lab ∧
    ∀ R w, lab R = some w → ∀ e ∈ X.P.Γ.E, e ⊆ (fun x : c ↦ ψ x.1) '' R → ¬ (χ.ΩS side).le w (X.P.φ e)
  have b := copies hp.feature p hY hψ
  have size : Kc.V.ncard ≤ k := (Nat.le_add_right ..).trans p
  obtain ⟨B,hB,hmem⟩ := parcels (kept C) (K := Kc) (θ := ω.length+1)
    (F := labelFee F k (sheets χ.Φ.V.ncard k)) (rot := rot) (M := M) (u₀ := u₀)
    (OuterGood χ.Φ side Kc ψ) Q b size (fun y l e h ↦ by
      have := (finite_isSideLabelling (χ := χ) (K := Kc) (ψ := ψ) (side := side) ω (hfinite y)).to_subtype
      let T : {lab | IsSideLabelling χ Kc ψ side ω (connectedComponent y) lab} → Roster P (Place χ) :=
        fun lab ↦ cut Kc (fun x : connectedComponent y ↦ ψ x.1) l (ω.length+1) (kept C)
          (fun X => Slice.missing side (fun x : connectedComponent y ↦ ψ x.1) lab.val X.P)
      have h₀ : ∀ lab, ReadyPlaces rot (T lab) M u₀ (parcelFee F k (sheets χ.Φ.V.ncard k)) := fun lab ↦
        ih.parcel hp.feature size hp.lines hY hψ hsheet y l (ω.length+1) e
          h.2.1 h.2.2.1 (lab := lab.1)
          (fun R hn ↦ (lab.2 R).2 fun hR ↦ hn hR.2) (fun R hR hsub ↦ by
            obtain ⟨w, hw, he⟩ := (lab.2 R).1 ⟨hR, hsub⟩
            exact ⟨w, hw, he⟩) h.2.2.2 b
      have count := label_count (hfinite y) hw (side_count hp.feature size hv b (hFD y))
      refine (ReadyPlaces.join count h₀).sub ?_ ?_
      · rintro _ X ⟨hX,⟨lab,hlab,hcol⟩,u⟩
        exact ⟨⟨lab,hlab⟩,hX,hcol,u⟩
      rintro _ _ _ _ X ⟨hX,⟨lab,hlab,hcol⟩,u⟩
      exact ⟨⟨lab,hlab⟩,hX,hcol,u⟩)
  refine ⟨_, hB.moves, ?_⟩
  rintro t z L r D v ⟨hord,𝓓,Z,K,hK,aH,haH,haHU,haHV⟩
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
    refine ⟨lab, fun R ↦ ⟨fun hR ↦ ?_, (hlab R).2⟩, fun R w hw e he hsub ↦ ?_⟩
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
  refine ⟨hK.family.location, hK.family.isolates hS hpos hord, X, hmem t z L r y _ X hgood ?_ hX hQc (cl.kept _ _ _ _ _ _ v ⟨aH.symm,haH.symm,hXim.coloured.symm⟩), aH, hXim⟩
  exact fun v hv ↦ ((hl v).1 hv).1

theorem side_repair [Nonempty α] (cl : stable C) (hd : χ.IsDisjoint)
    (cat : Catalogue χ k m) (n : ℕ) (hn : 4 ≤ n)
    {side : Set S} (hside : side ∈ χ.Φ.longSides) {ω : List α} (p : IsBorderLabels x side ω)
    (ih : SideCuts rot C M u₀ F k (sheets χ.Φ.V.ncard k) side ω)
    (hv : χ.Φ.V.ncard ≤ k) (hw : ω.length ≤ k) (c : 8*((ω.length+1)*n) ≤ k) :
    Repair rot (kept C) hd M u₀ (sideFee F k (sheets χ.Φ.V.ncard k) m) ((ω.length+1)*n)
      (sideFlaw (cap := cap) side n ω) := by
  have hS := χ.isSurface
  have : ConnectedSpace S := χ.connected
  have hω := p.1
  set N := (ω.length + 1) * n with hN
  have hpos : 0 < N := by positivity
  refine group cat
    (fun K => ∃ (D : TangleDatum cap χ) (𝓓 : Set (Set Shat)) (Z : Set Shat),
      IsSideData D side N ω 𝓓 Z K) (sideAt cap side N ω)
    (fun _ _ p q => side_place cl hd N hside ih hv hw hpos p q) ?_
  intro D hfl
  have h3 := D.P.fits.internally_three_connected
  obtain ⟨r, Θ, ℱ, X, hflaw, hsm, hlink, hmin⟩ := TangleDatum.exists_side_flaw hS h3 hside hn hω hfl
  obtain ⟨𝓓, Z, K, hK⟩ := X.exists_side_data hS hfl.2.1 rfl hpos hflaw hsm hlink hmin hω
  have h₁ := X.rep_gt
  have h₂ : D.rep ≤ D.ord := (tangleRep_spec D.rad D.ord D.𝒯).1
  exact ⟨K,hK.feature,hK.size.trans c,⟨D,𝓓,Z,hK⟩,fun _ i => ⟨by omega,𝓓,Z,K,hK,i⟩⟩

end PaintCost
#print axioms PaintCost.side_repair

end
end SCG.Hardy
