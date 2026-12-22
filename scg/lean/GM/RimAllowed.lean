import GM.RimPalette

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

variable [Nonempty ↥Fᶜ]
  {hp : p.IsCutFrame Φ Z ε} {hr : r.IsCutFrame Φ Z ε}
  {cp : ∀ Y, (p.fr Y).ρ ≤ b} {cr : ∀ Y, (r.fr Y).ρ ≤ b}
  {vp : ∀ Y i, i < (p.fr Y).R.k → ξ ((p.fr Y).secArm i) ∈ Ω.E}
  {vr : ∀ Y i, i < (r.fr Y).R.k → η ((r.fr Y).secArm i) ∈ Ω.E}

def Covered (p : GM19.Slice F D) (q : α ⊕ α) :=
  ∀ e ∈ D.Γ.E, χ.unionLE (label q) (D.P.φ e) → ∃ Y ∈ p.𝒲, cap.emb '' e ⊆ Y

theorem allowed (v : T.Allows s D.P)
    (w : ∀ Y i, i < (p.fr Y).R.k → W.on s (ξ ((p.fr Y).secArm i)))
    (u : legal χ q) (z : Covered p q) :
    (setOfLabels T q W p.isSurface p.connected Φ h b a₀).Allows s
      (piece p ξ hp h a₀ cp vp) := by
  have k : T.Allows s p.Q := v.image p.hf.symm p.isImage
  refine ⟨?_,?_,?_⟩
  · intro e he hi h2
    obtain ⟨e',g,_,l,_,n,i,x,hx⟩ := p.lift_φ ε he hi (fun _ _ => a₀) a₀ Z
    have a := (show (tilde e').ncard = 2 from n ▸ h2)
    have y := k.two _ g i a
    have o := p.Q.internal_2_mem _ g i a
    refine ⟨.inl (p.Q.φ e'),⟨y,fun r => p.not_above z g hx
      (from_mark (r := .inl (p.Q.φ e')) u o r)⟩,trivial,?_⟩
    change Sum.inl (Sum.inl (p.Q.φ e')) = Sum.inl (colour p ξ a₀ Z e)
    rw [colour,ite_eq_left hi,l]
  · intro e he hi h3
    obtain ⟨e',g,_,l,_,n,i,x,hx⟩ := p.lift_φ ε he hi (fun _ _ => a₀) a₀ Z
    have a := (show (tilde e').ncard = 3 from n ▸ h3)
    have y := k.three _ g i a
    have o := p.Q.internal_3_mem _ g i a
    refine ⟨.inr (p.Q.φ e'),⟨y,fun r => p.not_above z g hx
      (from_mark (r := .inr (p.Q.φ e')) u o r)⟩,trivial,?_⟩
    change Sum.inr (Sum.inl (p.Q.φ e')) = Sum.inr (colour p ξ a₀ Z e)
    rw [colour,ite_eq_left hi,l]
  intro e he t k
  have ha := p.border_arc ε he k.1
  have hni : ¬Painting.IsInternal e := fun hi => isInternal_iff_not_border.mp hi k.1
  have hd : Disjoint e Z := ((hp.long_iff t.val).mp t.2.2).mono_left k.2
  obtain ⟨Y,i,g,rfl⟩ := p.exists_pos ha
  refine ⟨(p.fr Y).code i,codeSet_mono (by have := cp Y; omega) ((p.fr Y).code_mem _),
    _,w Y i g,?_⟩
  change colour p ξ a₀ Z (p.arc Y i) = sector p ξ Y i
  rw [colour,ite_eq_right hni,ite_eq_left hd,border_arc p ξ a₀ g]

#print axioms allowed

end Rim
end Paint

end
end SCG.GMT
