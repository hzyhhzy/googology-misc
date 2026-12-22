import HardyGM.RowCover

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
variable {m : ℕ}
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


variable {A₀ : Set (ColouredPainting χ)} {a b d₁ d₂ : O} {i₀ r₀ : ℕ}
  {u : Amplifier} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

variable {D₀ : Wallet P χ} {L₀ : Slots P χ.Φ.longSides}
  {ℓ : ℕ}

variable {b₁ : Charge}

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {L' : Slots P χ'.Φ.longSides} {L₁ : Slots P χ.Φ.longSides}

open GM19.TangleDatum
variable [T2Space S] [T2Space Shat] {F₀ : Set S} {Φ₀ : GM19.Frame ↥F₀ᶜ}
  {N₀ Z₀ V₀ : Set ↥F₀ᶜ} {ε : Set ↥F₀ᶜ → Bool}
  {tag₀ : ↥F₀ᶜ → Option ZData}
  {token : α ⊕ α} {D₁ : TangleDatum cap χ} {ξ : Rim.Arrows D₁ β}
  {R₀ : GM19.Slice F₀ D₁} {hX : IsSurface ↥F₀ᶜ} {hC : ConnectedSpace ↥F₀ᶜ}
  {hπ : π.IsWQO} {badge : α} {B₀ : ℕ}
-- Adapted from GraphMinor/GM19/Section14ah.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

theorem row_repair [Infinite α]
    (hd : χ.IsDisjoint)
    (hk : (i = 2 ∧ Rim.label token ∈ χ.Ω2.E) ∨ (i = 3 ∧ Rim.label token ∈ χ.Ω3.E))
    (cat : Catalogue χ ν d) (hn : 4 ≤ n)
    (hB : rowSize (2*n*5^(2*m)) m (numCuffs S) ≤ ν)
    (rd : ∀ K : GM19.Drawing S, IsFeature χ.Φ K → K.V.ncard + K.E.ncard ≤ ν →
      ReadyPlaces rot (rowRoster cap hd C token K (2*n*5^(2*m))) M u₀ F) :
    Repair rot C hd M u₀ (joinFee F d) (4*n*5^(2*m)+3)
      (internalFlaw (cap := cap) m n i (Rim.label token)) := by
  let b := 2 * n * 5 ^ (2 * m)
  obtain ⟨I,ht,hr,κ,k,h𝓕⟩ := cat.bounded
  refine ⟨PaintCost.joined (fun x : I => rowRoster cap hd C token (κ x) b),
    ReadyPlaces.join hr (fun x => rd _ (k x).1 (k x).2), ?_⟩
  intro _ _ _ s D hm hfl
  unfold internalFlaw at hfl
  obtain ⟨𝒲, hc, hnum, hrad⟩ := theorem_12_4_proof D hd hk hn hfl
  have ha : 4 ≤ 5 ^ (2 * m) * n := by
    have : 1 ≤ 5 ^ (2 * m) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hbe : b = 2 * (5 ^ (2 * m) * n) := by simp only [b]; ring
  have hrep : 25 * (5 ^ (2 * m) * n) < D.rep := by
    have h₁ := hfl.1
    have h25 : 5 ^ (2 * m + 2) * n = 25 * (5 ^ (2 * m) * n) := by rw [pow_add]; ring
    omega
  have hex : ∀ W : ↥𝒲, ∃ fr : WheelFrame D W.1, fr.ρ = D.wheelRadius W.1 := fun W ↦ by
    have := hrad W.1 W.2
    exact exists_wheelFrame (hc.all_wheels W.1 W.2) (hc.bd_in_interior W.1 W.2) (hc.interior_vertex W.1 W.2) (by omega)
  choose fr hρ using hex
  have hb : ∀ W, (fr W).ρ ≤ b := fun W ↦ (hρ W).trans_le (hrad W.1 W.2)
  have hord : D.rep ≤ D.ord := (tangleRep_spec D.rad D.ord D.𝒯).1
  have hθ : 4 * n * 5 ^ (2 * m) + 3 = 2 * b + 3 := by simp only [b]; ring
  let s₀ : GM19.Slice (cutT (cap.emb ∘ Homeomorph.refl S) 𝒲) D := ⟨𝒲, fr, Homeomorph.refl S, IsFramePreservingHomeo.refl' _, D.isCutData hc _, rfl⟩
  obtain ⟨K, hF, hU, hV, hsize⟩ := s₀.exists_feature hb
  have hle : K.V.ncard + K.E.ncard ≤ 2 * (3 * (4 * b + 5) * (m + numCuffs S)) := hsize.trans (by
    gcongr)
  obtain ⟨v, f, hfp, hfU, hfV⟩ := h𝓕 K hF (hle.trans hB)
  let K₀ := κ v
  have hcut := D.isCutData hc f
  let r : Row D (Rim.label token) K₀ b :=
    { 𝒲 := 𝒲
      fr := fr
      f := f
      hf := hfp
      cut := hcut
      cov := hc.Z_covered
      hb := hb
      hU := by
        ext x
        have h₁ : f x ∈ K.U ↔ x ∈ K₀.U := by
          rw [← hfU]
          exact ⟨fun ⟨y, hy, e⟩ ↦ f.injective e ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩
        rw [← h₁, hU]
        rfl
      hV := by
        intro W i hi hs x hx
        have hsing : i ∈ s₀.sing W := ⟨hi, hs⟩
        have hfx : f x ∈ K.V := by
          rw [hV]
          rcases hx with h | h | h
          · have e : cap.emb (f x) = s₀.e (s₀.vx W i) := h.trans (s₀.e_vx W i).symm
            exact ⟨s₀.vx W i, .inl (mem_iUnion.mpr ⟨W, mem_iUnion₂.mpr ⟨_, hsing, .inl rfl⟩⟩), (cap.isEmbedding.injective e).symm⟩
          · have e : cap.emb (f x) = s₀.e (s₀.vx W (i + 1)) := h.trans (s₀.e_vx W (i + 1)).symm
            exact ⟨s₀.vx W (i + 1), .inl (mem_iUnion.mpr ⟨W, mem_iUnion₂.mpr ⟨_, hsing, .inr rfl⟩⟩), (cap.isEmbedding.injective e).symm⟩
          · have e : cap.emb (f x) = s₀.e (s₀.zx W i) := h.trans (s₀.e_zx W i).symm
            exact ⟨s₀.zx W i, .inr (mem_iUnion.mpr ⟨W, mem_iUnion₂.mpr ⟨_, hsing, rfl⟩⟩), (cap.isEmbedding.injective e).symm⟩
        rw [← hfV] at hfx
        obtain ⟨y, hy, e⟩ := hfx
        exact f.injective e ▸ hy }
  refine ⟨coverLoc 𝒲 hc.finite_wheels hc.pairwise_disjoint fr, ?_, ⟨v, D, hm, r, rfl⟩⟩
  refine coverLoc_isolates 𝒲 _ _ fr (by omega) (fun W ↦ ?_) ?_
  · have := hb W
    omega
  · omega

end PaintCost
#print axioms PaintCost.row_repair
end
end SCG.Hardy
