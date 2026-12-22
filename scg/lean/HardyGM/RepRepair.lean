import HardyGM.PartsAt
import GM.PivotRep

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

def parcelGroup (F : Fare) (n m : ℕ) := joinFee (parcelFee F n m) (m*2^n)
def repairGroup (F : Fare) (n m d : ℕ) := joinFee (parcelGroup F n m) d

-- Adapted from GraphMinor/GM19/Section10f.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

omit [T2Space Shat] in
theorem SmallerCuts.parcel [Nonempty α] (ih : SmallerCuts cap rot C M u₀ F n m)
    (hF : IsFeature χ.Φ K) (size : K.V.ncard ≤ n)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (b : CopyBound ψ m) (y : Y) (l : List S) (hl : l.length ≤ n) (u : ℕ)
    (g : ∀ {S' : Type} [TopologicalSpace S'] (cap' : IsCappedSurface (connectedComponent y) S'),
      smaller cap cap') :
    ReadyPlaces rot (cut K (fun x : connectedComponent y => ψ x.1) l u (kept C) (fun _ => True))
      M u₀ (parcelFee F n m) := by
  have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
  have := χ.connected
  let z : connectedComponent y → S := fun x => ψ x.1
  let D : ∀ X : Place χ, IsCutPlace χ K z l u X → FrameData χ.Φ X.P.Γ K z :=
    fun X hX ↦ frameData_of_cut χ.isSurface X.P.fits hX.inter hlines hY hψ hsheet y
  have sheet := b.uniform (connectedComponent y)
  refine price_part (hf := hF) (q₀ := fun _ => True) size hl ?_ D sheet ?_
  · exact fun a b hab hoff ↦ Subtype.ext (hψ.2.2.1 hoff (fun h ↦ hoff (hab ▸ h)) hab)
  intro X h
  have hfrag := (D X h).pull.frag
  obtain ⟨Shat₁,t₁,⟨cap₁⟩⟩ := exists_cappedSurface _ _ hfrag.isSurface hfrag.connected rfl
  exact ih K z hF size sheet (D X h) cap₁ (g cap₁)

theorem rep_place [Nonempty α] (cl : stable C) (hd : χ.IsDisjoint)
    (ih : SmallerCuts cap rot C M u₀ F k (sheets χ.Φ.V.ncard k))
    (n : ℕ) (p : Kc.V.ncard+Kc.E.ncard ≤ k) (hg : IsPartFeature cap χ Kc) :
    Repair rot (kept C) hd M u₀ (parcelGroup F k (sheets χ.Φ.V.ncard k)) n
      (fun D : TangleDatum cap χ => D.rep < n ∧ n ≤ D.ord ∧ D.IsFlawAt Kc) := by
  have hS := χ.isSurface
  have : ConnectedSpace S := χ.connected
  have : ConnectedSpace Shat := cap.connected
  obtain ⟨D₀, F₀, hp⟩ := hg
  have hKne : Kc.V ⊆ ⋃ e ∈ arcComponentsIn (Kc.U \ Kc.V), closure e := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := hp.feature.no_isolated_vertices v hv
    exact mem_biUnion he hve.1
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsheet⟩ := exists_cut_of_form hS D₀.P.fits hp.form hp.inter hp.lines hKne
  have b := copies hp.feature p hY hψ
  have size : Kc.V.ncard ≤ k := (Nat.le_add_right ..).trans p
  obtain ⟨B,hB,hmem⟩ := parcels (kept C) (K := Kc) (θ := 1)
    (fun c ↦ ∀ (Shat₁ : Type) [TopologicalSpace Shat₁], IsCappedSurface c Shat₁ → IsSimplerThan Shat₁ Shat)
    (fun _ _ => True) b size
    (fun y l e h => ih.parcel hp.feature size hp.lines hY hψ hsheet b y l e 1
      (fun c => Or.inl (difficulty_lt (h _ c))))
  refine ⟨_,hB.moves,?_⟩
  rintro t z pr s D v ⟨hrep,hord,F, Δ, K, α, hFl, hΔ, hbd, hnd, hm, hpart, htwo, hα, hαU, hαV⟩
  obtain ⟨y, hy, hsph⟩ := GraphMinor.GM19.discSide S Shat (cap.ofHomeo α) Kc F.U Δ hS (hpart.form.ofHomeo α hαU) hΔ hbd Y tY t2Y ψ hY hψ
  have hfin : (Kc.V ∩ α ⁻¹' D.P.Γ.V).Finite := Kc.finite_V.subset inter_subset_left
  have hrange : range (fun x : connectedComponent y ↦ ψ x.1) = α ⁻¹' (cap.emb ⁻¹' Δ) := by
    have : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
      ext z
      simp
    rw [this, hy]
    rfl
  obtain ⟨L, hL, X, hX, hXim⟩ := exists_place hS D.P.fits.internally_three_connected hd hFl hΔ hbd hnd hm hpart htwo hα hαU hαV
    hrange (l := hfin.toFinset.toList) (fun v ↦ by simp) hrep hord
  refine ⟨L,hL,X,hmem t z pr s y _ X (fun Shat₁ _ cap₁ ↦ ?_) (fun v hv ↦ ?_) hX trivial (cl.kept _ _ _ _ _ _ v ⟨α.symm,hα.symm,hXim.coloured.symm⟩),α,hXim⟩
  · exact simpler_of_sphere cap hFl.not_sphere (hsph Shat₁ cap₁)
  · exact (hfin.mem_toFinset.1 (Finset.mem_toList.1 hv)).1

theorem rep_repair [Nonempty α] (cl : stable C) (hd : χ.IsDisjoint)
    (ih : SmallerCuts cap rot C M u₀ F k (sheets χ.Φ.V.ncard k))
    (cat : Catalogue χ k m) (c : 4*n ≤ k) :
    Repair rot (kept C) hd M u₀ (repairGroup F k (sheets χ.Φ.V.ncard k) m)
      n (repFlaw (cap := cap) n) := by
  refine group cat (IsPartFeature cap χ)
    (fun K D => D.rep < n ∧ n ≤ D.ord ∧ D.IsFlawAt K)
    (fun _ _ p q => rep_place cl hd ih n p q) ?_
  have hS := χ.isSurface
  have : ConnectedSpace S := χ.connected
  have : ConnectedSpace Shat := cap.connected
  have hT := cap.isClosedSurface
  rintro D ⟨hrep,hord,hlt,hdist⟩
  have h₁ : (D.rep : ℕ∞) < Painting.rep D.rad := lt_of_lt_of_le (by exact_mod_cast hlt) hrep
  have h₂ : D.rep < D.ord := by omega
  have h3 := D.P.fits.internally_three_connected
  obtain ⟨F, hFl⟩ := TangleDatum.exists_repFlaw hS h3 h₁ h₂
  obtain ⟨S₁, S₂, hs, hnd, hm⟩ := hFl.has_non_disc
  obtain ⟨Δ, hΔ, hbd⟩ := exists_disc_of_lt_rep hFl.is_circuit hFl.lt_two_rep
  have hsides : S₁ = closure Δᶜ ∧ S₂ = Δ := by
    rcases isSidesOf_cases hT hΔ hbd hs with ⟨rfl, -⟩ | h
    · exact absurd hΔ hnd
    · exact h
  obtain ⟨rfl, rfl⟩ := hsides
  have hE := hFl.card_le
  have hdd : ((F.E.ncard + 4 : ℕ) : ℕ∞) < Painting.dist D.rad * 4 := by
    calc ((F.E.ncard + 4 : ℕ) : ℕ∞) < ((2 * (n + 2) : ℕ) : ℕ∞) := by
          have : F.E.ncard + 4 < 2 * (n + 2) := by omega
          exact_mod_cast this
      _ = 2 * ((n + 2 : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ 2 * (2 * Painting.dist D.rad) := by gcongr
      _ = Painting.dist D.rad * 4 := by ring
  obtain ⟨K, hK, htwo⟩ := TangleDatum.exists_flaw_part hS h3 hFl hs hnd hm hdd
  have hV : F.V.ncard = F.E.ncard := by
    obtain ⟨-, hFc⟩ := hFl.is_circuit
    exact IsCircuit.ncard_V hFc
  refine ⟨K,hK.feature,?_,⟨D,F,hK⟩,?_⟩
  · have := hK.V_le
    have := hK.E_le
    omega
  rintro H ⟨f,i,t,a⟩
  exact ⟨hlt,hord,F,S₂,K,f,hFl,hΔ,hbd,hnd,hm,hK,htwo,i,t,a⟩

end PaintCost
#print axioms PaintCost.rep_repair

end
end SCG.Hardy
