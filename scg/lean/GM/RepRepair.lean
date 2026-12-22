import GM.RepPlace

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
-- Adapted from GraphMinor/GM19/Section10f.lean (theorem_10_3_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

open GraphMinor.GM10

theorem rep_repair [Nonempty α] (ph : Phase m cap f) (v : Visible b0 Q) (hd : χ.IsDisjoint) (n : ℕ) :
    Repair b0 hd ((T.pull f).accepted A) n (repFlaw (cap := cap) n) := by
  refine group_flaws (4*n) (IsPartFeature cap χ)
    (fun K D => D.rep < n ∧ n ≤ D.ord ∧ D.IsFlawAt K)
    (fun _ k => rep_place ph v hd n k) ?_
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

#print axioms rep_repair

end Paint

end
end SCG.GMT
