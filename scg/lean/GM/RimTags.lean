import GM.RimChart
import GraphMinor.GM19.Section14af

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
open SCG.Buchholz Topology GM10 GM11 GM19.TangleDatum
namespace Rim
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] [T2Space S] [T2Space Shat]
  {α β I : Type} {χ : ColourScheme S α} {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {Ω : QuasiOrder β} {A : Set (ColouredPainting χ)}
  {D D' : TangleDatum cap χ} {F : Set S} {Z : Set ↥Fᶜ} {Φ : GM19.Frame ↥Fᶜ}
  {ε : Set ↥Fᶜ → Bool} {p : GM19.Slice F D} {r : GM19.Slice F D'}
  {b n : ℕ} {W : SCG.Upper.Family P β} {a₀ : α} {s : P.Pt}
  {T : Palette P χ} {d : O}

variable {q : α ⊕ α} {ξ : Arrows D β} {η : Arrows D' β}
  {hX : IsSurface ↥Fᶜ} {hC : ConnectedSpace ↥Fᶜ} {h : Ω.IsWQO}

variable {N V : Set ↥Fᶜ} {t : ↥Fᶜ → Option ZData}
  {x y : Chart cap χ Ω F b} {ω : Ω.IsWQO}
-- Adapted from GraphMinor/GM19/Section14af.lean (exists_pair_slices).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

def accessory (a : aligned N Z ε t x) (z : ↥Z) : β × β :=
  let w := x.p.pick (show z.val ∈ x.p.markZ from a.2.1.symm ▸ z.2)
  (x.p.zsec x.ξ w,x.p.zhub x.ξ w)

theorem accessory_on (a : aligned N Z ε t x) (m : Ready W s x) :
    ∀ z : ↥Z, (W.pair W).on s (accessory a z) := by
  intro z
  have e : z.val ∈ x.p.markZ := a.2.1.symm ▸ z.2
  have u : ∀ A ∈ (coverLoc x.p.𝒲 x.p.cut.finite x.p.cut.disj x.p.fr).arms,
      x.ξ A ∈ {r | W.on s r} := m
  exact ⟨x.p.zsec_mem u (x.p.pick_spec e).1,x.p.zhub_mem u (x.p.pick_spec e).1⟩

theorem special (a : aligned N Z ε t x) (c : aligned N Z ε t y)
    (u : each (fun _ : ↥Z => both Ω.le Ω.le) (accessory a) (accessory c)) :
    Special Ω x.p y.p x.ξ y.ξ := by
  intro Y i m U k n h
  have hz : x.p.zx Y i ∈ Z := a.2.1 ▸ mem_iUnion.mpr ⟨Y,mem_iUnion₂.mpr ⟨_,m,rfl⟩⟩
  have hy : y.p.zx U k ∈ Z := h ▸ hz
  have e₁ := (x.p.ztag_zx m).symm.trans (a.2.2.2 _ hz)
  have e₂ := (y.p.ztag_zx n).symm.trans (c.2.2.2 _ hy)
  rw [← h] at e₂
  let z : ↥Z := ⟨_,hz⟩
  have p : x.p.pick (show z.val ∈ x.p.markZ from a.2.1.symm ▸ z.2) = (Y,i) :=
    x.p.pick_eq _ m rfl
  have r : y.p.pick (show z.val ∈ y.p.markZ from c.2.1.symm ▸ z.2) = (U,k) :=
    y.p.pick_eq _ n h
  have v := u z
  simp only [both,accessory,p,r] at v
  refine ⟨Option.some.inj (e₁.trans e₂.symm),v.1,fun hc hc' => ?_⟩
  have w := v.2
  simp only [GM19.Slice.zhub, dite_eq_left hc, dite_eq_left hc'] at w
  exact w

#print axioms special

end Rim
end Paint

end
end SCG.GMT
