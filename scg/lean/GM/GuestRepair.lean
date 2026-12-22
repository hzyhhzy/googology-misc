import GM.GuestPieces
import GM.PinRepair

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
open SCG.Buchholz Topology GM10 GM11 GM19.TangleDatum
namespace Pivot.Guests
open Rim Pins
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] [T2Space S] [T2Space Shat]
  {α β I : Type} {χ : ColourScheme S α} {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {Ω : QuasiOrder β} {A : Set (ColouredPainting χ)}
  {D D' : TangleDatum cap χ} {F : Set S} {Z : Set ↥Fᶜ} {Φ : GM19.Frame ↥Fᶜ}
  {ε : Set ↥Fᶜ → Bool} {p : GM19.Slice F D} {r : GM19.Slice F D'}
  {b n : ℕ} {W : SCG.Upper.Family P β} {a₀ : α} {s : P.Pt}
  {T : Palette P χ} {d : O}

variable {q : α ⊕ α} {v : List (α ⊕ α)} {N : ℕ} {ξ : Arrows D β}
  {hX : IsSurface ↥Fᶜ} {hC : ConnectedSpace ↥Fᶜ} {h : Ω.IsWQO}

variable {rot : Pivot χ.Ω3}

-- Adapted from GraphMinor/GM19/Section14ag.lean (rowPlaces_wellBehaved).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem priced_rows [Infinite α] (hd : χ.IsDisjoint)
    (cl : IsPaintingClass χ A) (l : legal χ q)
    (guard : Protected A) (rare : Scarce A N (q::v))
    (fund : Access rot T (q::v)) (ih : Earlier N v.length)
    (K : GM19.Drawing S) (b : ℕ) : Priced rot highCharge (rows cap hd T A q K b) := by
  intro _ Q f β Ω W z
  by_cases h : ∃ D : TangleDatum cap χ, Nonempty (Row D (label q) K b)
  case neg =>
    apply Paid.vacuous z.cost.vis
    rintro s x ⟨⟨D,_,r,_⟩,_⟩
    exact h ⟨D,⟨r⟩⟩
  obtain ⟨D,⟨r⟩⟩ := h
  have hprop : K.IsProper := by
    rintro x ⟨hxb, hxU⟩
    exfalso
    exact disjoint_left.mp r.T_inter ((r.slice rfl).bd_sub_T hxb) hxU
  have : ConnectedSpace S := χ.connected
  have hR : K.R.Finite := GM07.finite_regions_of_isProper χ.isSurface hprop
  let M := sUnion '' 𝒫 K.R
  have : Finite ↥M := (hR.finite_subsets.image sUnion).to_subtype
  let V (i : ↥M) := (Subtype.val : ↥i.valᶜ → S) ⁻¹' K.V
  let L (i : ↥M) := charts cap Ω (T.pull f) q A W b (V i)
  have pay : ∀ i, Paid highCharge (L i) (compareChart rot hd) :=
    fun i => chart_bound hd cl l (T := T.pull f) guard rare (fund.pull f) ih z
      (K.finite_V.preimage Subtype.val_injective.injOn)
  refine (Paid.sigma z.cost.vis pay).represent (fun x c => x = c.2.view hd) ?_ ?_
  · rintro s ⟨Y,ξ⟩ ⟨m,g⟩
    change ∃ D : TangleDatum cap χ, (T.accepted A).on (f.atP s) D.P ∧
      ∃ r : Row D (label q) K b, Y = r.place hd at m
    obtain ⟨U,r₀,r',rfl⟩ := m
    let i : ↥M := ⟨r'.T,_,sep_subset _ _,r'.T_eq.symm⟩
    let x : Chart cap χ Ω i.val b :=
      ⟨U,r'.slice rfl,ξ,r'.hb,fun A h => z.valid _ _ (g A h)⟩
    exact ⟨⟨i,x⟩,⟨r₀,r'.cov,g,limits r' rfl⟩,rfl⟩
  rintro _ _ _ _ rfl rfl a
  cases a
  assumption

theorem good_rows [Infinite α] (hd : χ.IsDisjoint)
    (cl : IsPaintingClass χ A) (l : legal χ q)
    (guard : Protected A) (rare : Scarce A N (q::v))
    (fund : Access rot T (q::v)) (ih : Earlier N v.length)
    {i : ℕ} (hk : (i = 2 ∧ label q ∈ χ.Ω2.E) ∨ (i = 3 ∧ label q ∈ χ.Ω3.E))
    (K : GM19.Drawing S) (b : ℕ) : Good rot highCharge (rows cap hd T A q K b) := by
  refine ⟨IsWellBehavedPlaces.mono (rowPlaces_wellBehaved hd cl (static₂ χ cap) hk K b) ?_,
    priced_rows hd cl l guard rare fund ih K b⟩
  rintro x ⟨s,D,m,r,h⟩
  exact ⟨D,m.1,r,h⟩

-- Adapted from GraphMinor/GM19/Section14ah.lean (theorem_14_1_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem repair [Infinite α] (hd : χ.IsDisjoint)
    (cl : IsPaintingClass χ A) (l : legal χ q)
    (guard : Protected A) (rare : Scarce A N (q::v))
    (fund : Access rot T (q::v)) (ih : Earlier N v.length)
    {i : ℕ} (hk : (i = 2 ∧ label q ∈ χ.Ω2.E) ∨ (i = 3 ∧ label q ∈ χ.Ω3.E))
    (m n : ℕ) (hn : 4 ≤ n) : Repair rot highCharge hd (T.accepted A) (4*n*5^(2*m)+3)
      (internalFlaw (cap := cap) m n i (label q)) := by
  have hS := χ.isSurface
  let b := 2 * n * 5 ^ (2 * m)
  obtain ⟨𝓕, hf, h𝓕⟩ := GM19.theorem_5_2_proof S hS χ.connected χ.Φ
    (2 * (3 * (4 * b + 5) * (m + numCuffs S)))
  have : Finite 𝓕 := hf
  refine ⟨Paint.join (fun K : 𝓕 => rows cap hd T A q K.1 b),
    Good.join (fun K => good_rows hd cl l guard rare fund ih hk K.1 b), ?_⟩
  intro s D hm hfl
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
  obtain ⟨K₀, hK₀, f, hfp, hfU, hfV⟩ := h𝓕 K hF hle
  have hcut := D.isCutData hc f
  let r : Row D (label q) K₀ b :=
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
  refine ⟨coverLoc 𝒲 hc.finite_wheels hc.pairwise_disjoint fr, ?_, ⟨⟨K₀, hK₀⟩, D, hm, r, rfl⟩⟩
  refine coverLoc_isolates 𝒲 _ _ fr (by omega) (fun W ↦ ?_) ?_
  · have := hb W
    omega
  · omega

#print axioms repair

end Pivot.Guests
end Paint

end
end SCG.GMT
