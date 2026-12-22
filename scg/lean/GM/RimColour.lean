import GM.Sectors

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

-- Adapted from GraphMinor/GM19/Section14aa.lean (borderCol, cutφ, colPaint).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

abbrev Arrows (D : TangleDatum cap χ) (β : Type) := Arm D.P.Γ → β

def sector (p : GM19.Slice F D) (ξ : Arrows D β) (W : ↥p.𝒲) (i : ℕ) : Letter α β :=
  Sum.inr ((p.fr W).code i,ξ ((p.fr W).secArm i))

def border (p : GM19.Slice F D) (ξ : Arrows D β) (a₀ : α) (e : Set ↥Fᶜ) : Letter α β :=
  if h : ∃ W t, t < (p.fr W).R.k ∧ e = p.arc W t then
    sector p ξ h.choose h.choose_spec.choose else .inl a₀

def colour (p : GM19.Slice F D) (ξ : Arrows D β) (a₀ : α) (Z : Set ↥Fᶜ) (e : Set ↥Fᶜ) :
    Letter α β :=
  if Painting.IsInternal e then .inl (p.Q.φ (Subtype.val '' e))
    else if Disjoint e Z then border p ξ a₀ e else .inl a₀

theorem border_arc (p : GM19.Slice F D) (ξ : Arrows D β) (a₀ : α) {W : ↥p.𝒲} {t : ℕ}
    (hp : t < (p.fr W).R.k) : border p ξ a₀ (p.arc W t) = sector p ξ W t := by
  have h : ∃ W' t', t' < (p.fr W').R.k ∧ p.arc W t = p.arc W' t' := ⟨W,t,hp,rfl⟩
  rw [border,dite_eq_left h]
  have key : ∀ W' t', t' < (p.fr W').R.k → p.arc W t = p.arc W' t' →
      sector p ξ W' t' = sector p ξ W t := by
    intro W' t' h' e
    obtain rfl := p.arc_wheel e
    rw [p.arc_pos W hp h' e]
  exact key _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2

variable [Nonempty ↥Fᶜ]

def piece (p : GM19.Slice F D) (ξ : Arrows D β) (hF : p.IsCutFrame Φ Z ε) (h : Ω.IsWQO) (a₀ : α)
    (bound : ∀ W, (p.fr W).ρ ≤ b)
    (valid : ∀ W i, i < (p.fr W).R.k → ξ ((p.fr W).secArm i) ∈ Ω.E) :
    ColouredPainting (scheme χ p.isSurface p.connected Φ h b a₀) where
  Γ := p.paint ε
  φ := colour p ξ a₀ Z
  fits := p.paint_fits hF
  internal_2_mem e he hi h2 := by
    obtain ⟨e',g,_,w,_,n,u,_⟩ := p.lift_φ ε he hi (fun _ _ => a₀) a₀ Z
    change colour p ξ a₀ Z e ∈ (inner β χ.Ω2).E
    rw [colour,ite_eq_left hi,w]
    exact mem_image_of_mem _ (p.Q.internal_2_mem _ g u (n ▸ h2))
  internal_3_mem e he hi h3 := by
    obtain ⟨e',g,_,w,_,n,u,_⟩ := p.lift_φ ε he hi (fun _ _ => a₀) a₀ Z
    change colour p ξ a₀ Z e ∈ (inner β χ.Ω3).E
    rw [colour,ite_eq_left hi,w]
    exact mem_image_of_mem _ (p.Q.internal_3_mem _ g u (n ▸ h3))
  border_mem e he c hc hbs := by
    classical
    have ha := p.border_arc ε he hbs.1
    have hni : ¬ Painting.IsInternal e := fun hi ↦ isInternal_iff_not_border.mp hi hbs.1
    change colour p ξ a₀ Z e ∈ _
    rw [colour, ite_eq_right hni]
    change _ ∈ ((if Φ.isLong c then longOrder α Ω b else QuasiOrder.single (Sum.inl a₀))).E
    have hc' : c ∈ arcComponentsIn (bd ↥Fᶜ \ p.markN) := by
      have : c ∈ arcComponentsIn (bd ↥Fᶜ \ Φ.V) := hc
      rwa [hF.V_eq] at this
    by_cases hl : Φ.isLong c
    · rw [ite_eq_left hl]
      have hdis : Disjoint e Z := ((hF.long_iff c).mp hl).mono_left hbs.2
      rw [ite_eq_left hdis]
      obtain ⟨W, t, hp, rfl⟩ := p.exists_pos ha
      rw [border_arc p ξ a₀ hp]
      exact mem_image_of_mem _ ⟨codeSet_mono (by have := bound W; omega)
        ((p.fr W).code_mem _),valid W t hp⟩
    · rw [ite_eq_right hl]
      have hnd : ¬ Disjoint c p.markZ := fun hd ↦ hl ((hF.long_iff c).mpr (hF.Z_eq ▸ hd))
      obtain ⟨z, hzc, hz⟩ := not_disjoint_iff.mp hnd
      obtain ⟨W, hz⟩ := mem_iUnion.mp hz
      obtain ⟨i, hi, rfl⟩ := mem_iUnion₂.mp hz
      obtain rfl : c = p.arc W i := arcComp_eq_of_mem hc' (p.arc_side hi) hzc (p.zx_arc W i)
      obtain ⟨x, hx⟩ := ha.1
      obtain rfl : e = p.arc W i := arcComp_eq_of_mem ha (p.arc_mem W i) hx (hbs.2 hx)
      have hnd' : ¬ Disjoint (p.arc W i) Z := fun hd ↦ hnd (hF.Z_eq ▸ hd)
      rw [ite_eq_right hnd']
      rfl

#print axioms piece

end Rim
end Paint

end
end SCG.GMT
