import HardyGM.ArcPieces
import HardyGM.DistRepair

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
-- Adapted from GraphMinor/GM19/Section10j.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

theorem narrow_dist_place [Nonempty α] (cl : stable C) (hd : χ.IsDisjoint)
    (ih : NarrowCuts cap rot C M u₀ F k (sheets χ.Φ.V.ncard k))
    (n : ℕ) (p : Kc.V.ncard+Kc.E.ncard ≤ k)
    (hg : ∃ (D : TangleDatum cap χ) (𝓓 : Set (Set Shat)), IsOuterData D n 𝓓 Kc) :
    Repair rot (kept C) hd M u₀ (parcelGroup F k (sheets χ.Φ.V.ncard k)) (n+1) (near cap n Kc) := by
  have hS := χ.isSurface
  have : ConnectedSpace S := χ.connected
  obtain ⟨D₀, 𝓓₀, hp⟩ := hg
  have hKne : Kc.V ⊆ ⋃ e ∈ arcComponentsIn (Kc.U \ Kc.V), closure e := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := hp.feature.no_isolated_vertices v hv
    exact mem_biUnion he hve.1
  obtain ⟨𝓞, 𝓛, h𝓞, h𝓛, hO, hL, hU⟩ := hp.pieces
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsheet, -⟩ := exists_pullData_of_shape hS D₀.P.fits hp.inter hp.lines hKne h𝓞 h𝓛 hO hL hU
  have b := copies hp.feature p hY hψ
  have size : Kc.V.ncard ≤ k := (Nat.le_add_right ..).trans p
  obtain ⟨B,hB,hmem⟩ := parcels (kept C) (K := Kc) (θ := 2)
    (fun c ↦ (∀ (Shat₁ : Type) [TopologicalSpace Shat₁], IsCappedSurface c Shat₁ → Nonempty (Shat₁ ≃ₜ Shat)) ∧
      numCuffs c < numCuffs S ∧ (IsOrientableSurface c → IsOrientableSurface S))
    (fun _ _ => True) b size
    (fun y l e h => ih.parcel hp.feature size hp.lines hY hψ hsheet b y l e 2
      (fun c => Or.inr ⟨difficulty_same (h.1 _ c).some,h.2.1,h.2.2⟩) (by have := h.2.1;omega))
  refine ⟨_, hB.moves, ?_⟩
  rintro t z L s D v ⟨hord,𝓓,K,hK,α,hα,hαU,hαV⟩
  obtain ⟨y, hy, hhat, hc, hO'⟩ := GraphMinor.GM19.outerSide S Shat (cap.ofHomeo α) Kc 𝓓 hS (hK.shape.ofHomeo α hαU) Y tY t2Y ψ hY hψ
  have hfin : (Kc.V ∩ α ⁻¹' D.P.Γ.V).Finite := Kc.finite_V.subset inter_subset_left
  let Q : ColouredPainting χ := D.P.image α.symm hα.symm
  have hQ : IsColouredImage α.symm D.P Q := ColouredPainting.isImage_image _ _ _
  have I : IsColouredImage α Q D.P := hQ.symm
  have hrange : range (fun x : connectedComponent y ↦ ψ x.1) = α ⁻¹' ⋂ p ∈ discPairs cap 𝓓, Prod.snd p := by
    have : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
      ext z
      simp
    rw [this, hy, iInter_discPairs]
    ext x
    simp [IsCappedSurface.ofHomeo]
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
    exact mem_iInter₂.2 fun Δ hΔ ↦ hK.outer _ hvK Δ hΔ
  have hπ : ∀ p ∈ discPairs cap 𝓓, ∀ v ∈ D.P.Γ.V, v ∈ p.1 → v ∈ p.2 → α.symm v ∈ Kc.U := by
    rintro _ ⟨Δ, hΔ, rfl⟩ v hv h₁ h₂
    have := hK.roots Δ hΔ v hv h₁ h₂
    rw [← hαU] at this
    obtain ⟨z, hz, rfl⟩ := this
    rwa [α.symm_apply_apply]
  have hm : (discPairs cap 𝓓).ncard ≤ 2 := le_trans (ncard_image_le hK.finite) hK.card
  have hanc : IsAnchored Q.Γ Kc := hK.anchored.image hαU I.V
  obtain ⟨X, hXP, hX, hXim⟩ := hK.family.exists_place (K := Kc) hd hα I hrange hinter hanc hl hr hπ hm
  refine ⟨hK.family.location, hK.family.isolates hS (by omega) hord, X, hmem t z L s y _ X ⟨hhat, hc, ?_⟩ ?_ hX trivial (cl.kept _ _ _ _ _ _ v ⟨α.symm,hα.symm,hXim.coloured.symm⟩), α, hXim⟩
  · exact hO'
  · exact fun v hv ↦ ((hl v).1 hv).1


theorem narrow_dist_repair [Nonempty α] (cl : stable C) (hd : χ.IsDisjoint)
    (ih : NarrowCuts cap rot C M u₀ F k (sheets χ.Φ.V.ncard k))
    (cat : Catalogue χ k m) (c : 8*(n+1) ≤ k) :
    Repair rot (kept C) hd M u₀ (repairGroup F k (sheets χ.Φ.V.ncard k) m) (n+1+1) (distanceFlaw (cap := cap) n) := by
  let n := n+1
  refine group cat
    (fun K => ∃ (D : TangleDatum cap χ) (𝓓 : Set (Set Shat)), IsOuterData D n 𝓓 K)
    (near cap n) (fun _ _ p q => narrow_dist_place cl hd ih n p q) ?_
  intro D hfl
  obtain ⟨𝓓, K, hK⟩ := GM19.distanceFlaw D (show 1 ≤ n by omega) hfl
  have h₁ := hfl.1
  have h₂ : D.rep ≤ D.ord := (tangleRep_spec D.rad D.ord D.𝒯).1
  exact ⟨K,hK.feature,hK.size.trans c,⟨D,𝓓,hK⟩,fun _ i => ⟨by omega,𝓓,K,hK,i⟩⟩


end PaintCost
#print axioms PaintCost.narrow_dist_repair

end
end SCG.Hardy
