import HardyGM.RepRepair
import GM.PivotFree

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
-- Adapted from GraphMinor/GM19/FreeShape.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

def plucked [Nonempty W₀] (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ))
    (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) (m : ℕ)
    (hf : IsFeature χ.Φ K) (d₀ : FrameData χ.Φ Γ K ψ) (q : ColouredPainting χ → Prop)
    (a₀ : α) (flip : Set W₀ → Bool) :=
    ∃ B : Roster P (ColouredPainting (fragScheme χ a₀ d₀ hf flip)),
      (∀ (x : ColouredPainting χ) (d : FrameData χ.Φ x.Γ K ψ) (a : IsAnchored x.Γ K),
        q x → ∀ t z L s, ((kept C).part t z L).on s x →
        (B.part t (sliceSize K.V.ncard m z) L).on s (fragPainting d₀ hf flip x d a)) ∧
      Check (kept B) (Pivot.flex (χ := fragScheme χ a₀ d₀ hf flip) rot) M u₀ F

def SameCuts (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ))
    (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) (n m : ℕ) :=
  ∀ {W : Type} [TopologicalSpace W] [T2Space W] [Nonempty W]
    (K : GM19.Drawing S) (ψ : W → S) (hf : IsFeature χ.Φ K),
    K.V.ncard ≤ n → SheetBound ψ m →
    ∀ (x : ColouredPainting χ) (d : FrameData χ.Φ x.Γ K ψ), IsAnchored x.Γ K →
      ∀ (a₀ : α) (flip : Set W → Bool), IsPaperFlip χ.Φ K ψ d.pull.frag.isSurface flip →
      Nonempty (W ≃ₜ S) → (fragScheme χ a₀ d hf flip).IsRefinement χ →
      plucked rot C M u₀ F m hf d (fun _ => True) a₀ flip

-- Adapted from GraphMinor/GM19/FreeFrame.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

omit [T2Space Shat] in
theorem SameCuts.parcel [Nonempty α] (ih : SameCuts rot C M u₀ F k m)
    (hF : IsFeature χ.Φ K) (size : K.V.ncard ≤ k)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (y : Y) (l : List S) (n : ℕ) (hl : l.length ≤ k) (hhom : Nonempty (connectedComponent y ≃ₜ S))
    (hinj : InjOn ψ (connectedComponent y))
    (hconn : ∀ s ∈ χ.Φ.longSides, (s ∩ (ψ '' connectedComponent y)) \ K.U = ∅ ∨ IsPathConnected ((s ∩ (ψ '' connectedComponent y)) \ K.U))
    (hcount : (∃ s ∈ χ.Φ.longSides, s ∩ (ψ '' connectedComponent y) ⊆ K.U) ∨
      K.V.ncard < (χ.Φ.V ∩ ((ψ '' connectedComponent y)ᶜ ∪ K.U)).ncard)
    (b : CopyBound ψ m) :
    ReadyPlaces rot (cut K (fun x : connectedComponent y => ψ x.1) l n (kept C) (fun _ => True))
      M u₀ (parcelFee F k m) := by
  have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
  have := χ.connected
  let z : connectedComponent y → S := fun x => ψ x.1
  let D : ∀ X : Place χ, IsCutPlace χ K z l n X → FrameData χ.Φ X.P.Γ K z :=
    fun X hX ↦ frameData_of_cut χ.isSurface X.P.fits hX.inter hlines hY hψ hsheet y
  have sheet := b.uniform (connectedComponent y)
  refine price_part (hf := hF) (q₀ := fun _ => True) size hl ?_ D sheet ?_
  · exact fun a b hab hoff ↦ Subtype.ext (hψ.2.2.1 hoff (fun h ↦ hoff (hab ▸ h)) hab)
  intro X h a₀ flip test
  have hr : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
    ext z
    simp
  have k := fragScheme_isRefinement (D X h) hF flip a₀ hhom
    (fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab)) (by rw [hr]; exact hconn) (by rw [hr]; exact hcount)
  exact ih K z hF size sheet X.P (D X h) h.anchored a₀ flip test hhom k

theorem free_place [Nonempty α] (cl : stable C) (hd : χ.IsDisjoint)
    (same : SameCuts rot C M u₀ F k (sheets χ.Φ.V.ncard k))
    (ih : SmallerCuts cap rot C M u₀ F k (sheets χ.Φ.V.ncard k))
    (n : ℕ) (p : Kc.V.ncard+Kc.E.ncard ≤ k)
    (hg : ∃ (D : TangleDatum cap χ) (Δ Z : Set Shat), IsFreeData D n Δ Z Kc) :
    Repair rot (kept C) hd M u₀ (parcelGroup F k (sheets χ.Φ.V.ncard k)) (n+1) (freeAt cap n Kc) := by
  have hS := χ.isSurface
  have : ConnectedSpace S := χ.connected
  have hT := cap.isClosedSurface
  obtain ⟨D₀, Δ₀, Z₀, hp⟩ := hg
  have hKne : Kc.V ⊆ ⋃ e ∈ arcComponentsIn (Kc.U \ Kc.V), closure e := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := hp.feature.no_isolated_vertices v hv
    exact mem_biUnion he hve.1
  obtain ⟨𝓞, 𝓛, h𝓞, h𝓛, hO, hL, hU⟩ := hp.pieces
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsheet, -⟩ := exists_pullData_of_shape hS D₀.P.fits hp.inter hp.lines hKne h𝓞 h𝓛 hO hL hU
  have b := copies hp.feature p hY hψ
  have size : Kc.V.ncard ≤ k := (Nat.le_add_right ..).trans p
  obtain ⟨B,hB,hmem⟩ := parcels (kept C) (K := Kc) (θ := 2) (FreeGood χ.Φ Kc Shat ψ)
    (fun _ _ => True) b size (fun y l e h ↦ by
      rcases h.2.2 with h₃ | ⟨h₁,h₂,h₄,h₅⟩
      · exact ih.parcel hp.feature size hp.lines hY hψ hsheet b y l e 2
          (fun c => Or.inr ⟨difficulty_same (h.1 _ c).some,h₃,h.2.1⟩)
      exact same.parcel hp.feature size hp.lines hY hψ hsheet y l 2 e h₁ h₂ h₄ h₅ b)
  refine ⟨_, hB.moves, ?_⟩
  rintro t z L s D v ⟨hord,Δ,Z,K,hK,α,hα,hαU,hαV⟩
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
  refine ⟨hK.family.location, hK.family.isolates hS (by omega) hord, X, hmem t z L s y _ X hgood ?_ hX trivial (cl.kept _ _ _ _ _ _ v ⟨α.symm,hα.symm,hXim.coloured.symm⟩), α, hXim⟩
  exact fun v hv ↦ ((hl v).1 hv).1


theorem free_repair [Nonempty α] (cl : stable C) (hd : χ.IsDisjoint)
    (same : SameCuts rot C M u₀ F k (sheets χ.Φ.V.ncard k))
    (ih : SmallerCuts cap rot C M u₀ F k (sheets χ.Φ.V.ncard k))
    (cat : Catalogue χ k m) (c : 8*n ≤ k) :
    Repair rot (kept C) hd M u₀ (repairGroup F k (sheets χ.Φ.V.ncard k) m) (n+1) (freedomFlaw (cap := cap) n) := by
  refine group cat
    (fun K => ∃ (D : TangleDatum cap χ) (Δ Z : Set Shat), IsFreeData D n Δ Z K)
    (freeAt cap n) (fun _ _ p q => free_place cl hd same ih n p q) ?_
  intro D hfl
  obtain ⟨Δ,Z,K,hK⟩ := GM19.freedomFlaw D hfl
  have h₁ := hfl.1
  have h₂ : D.rep ≤ D.ord := (tangleRep_spec D.rad D.ord D.𝒯).1
  exact ⟨K,hK.feature,hK.size.trans c,⟨D,Δ,Z,hK⟩,fun _ i => ⟨by omega,Δ,Z,K,hK,i⟩⟩

end PaintCost
#print axioms PaintCost.free_repair

end
end SCG.Hardy
