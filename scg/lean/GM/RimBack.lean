import GM.RimDecode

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
-- Adapted from GraphMinor/GM19/Section14ae.lean (Family.exists_pair).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

def atCut (hd : χ.IsDisjoint) (p : GM19.Slice F D) (ξ : Arrows D β) : Labelled χ β :=
  ⟨⟨hd,D.P,coverLoc p.𝒲 p.cut.finite p.cut.disj p.fr⟩,ξ⟩

def Special (Ω : QuasiOrder β) (p : GM19.Slice F D) (r : GM19.Slice F D')
    (ξ : Arrows D β) (η : Arrows D' β) :=
  ∀ Y i, i ∈ p.sing Y → ∀ U t, t ∈ r.sing U → p.zx Y i = r.zx U t →
    p.zdata Y i = r.zdata U t ∧
    Ω.le (ξ ((p.fr Y).secArm i)) (η ((r.fr U).secArm t)) ∧
    ∀ (hc : (p.fr Y).H.V.ncard ≠ 1) (hc' : (r.fr U).H.V.ncard ≠ 1),
      Ω.le (ξ ((p.fr Y).hubArm hc)) (η ((r.fr U).hubArm hc'))

theorem back [Infinite α]
    (dp : ∀ C ∈ cuffs ↥Fᶜ, ε C = p.cuffDir C)
    (dr : ∀ C ∈ cuffs ↥Fᶜ, ε C = r.cuffDir C)
    (tag : Special Ω p r ξ η)
    (l : linear (piece p ξ hp h a₀ cp vp) (piece r η hr h a₀ cr vr))
    (hd : χ.IsDisjoint) : outline Ω (atCut hd p ξ) (atCut hd r η) := by
  obtain ⟨v,e,g⟩ := l
  obtain ⟨read,start,c,c',z,hx,hy⟩ := local_encoding p r ξ η a₀
  let Ωc := (longOrder α Ω b).comap read
  have a : CutPair p r ε Φ Z v e Ω ξ η c c' start Ωc := by
    refine ⟨hp,hr,p.march_arc dp,r.march_arc dr,g.isLinear,g.respects,?_,?_,?_,?_⟩
    · intro t m i
      have j := GM19.Family.internal_of_infl (sa := p) (sb := r) g.isLinear m i
      have k := g.isLinear.edge_mem _ m
      have w := g.isLinear.edge_size _ m
      obtain ⟨u,u₁,_,u₂,_,u₃,u₄,_⟩ := p.lift_φ ε m i c start Z
      obtain ⟨y,y₁,_,y₂,_,y₃,y₄,_⟩ := r.lift_φ ε k j c' start Z
      rw [GM19.Slice.cutφ,ite_eq_left i,GM19.Slice.cutφ,ite_eq_left j,u₂,y₂]
      rcases (p.paint ε).edge_shape _ m with ⟨m₂,_⟩|⟨m₃,_⟩
      · have d := g.le_internal_2 t m i m₂
        change (inner β χ.Ω2).le (colour p ξ a₀ Z t) (colour r η a₀ Z (e t)) at d
        rw [colour,ite_eq_left i,colour,ite_eq_left j,u₂,y₂] at d
        exact Or.inl ⟨p.Q.internal_2_mem _ u₁ u₄ (u₃.symm.trans m₂),
          r.Q.internal_2_mem _ y₁ y₄ (y₃.symm.trans (w.trans m₂)),decode_inner d⟩
      have d := g.le_internal_3 t m i m₃
      change (inner β χ.Ω3).le (colour p ξ a₀ Z t) (colour r η a₀ Z (e t)) at d
      rw [colour,ite_eq_left i,colour,ite_eq_left j,u₂,y₂] at d
      exact Or.inr (Or.inl ⟨p.Q.internal_3_mem _ u₁ u₄ (u₃.symm.trans m₃),
        r.Q.internal_3_mem _ y₁ y₄ (y₃.symm.trans (w.trans m₃)),decode_inner d⟩)
    · intro t m i R a l hR
      have w := g.le_border _ m R a ⟨i,hR⟩
      change (if Φ.isLong R then longOrder α Ω b else QuasiOrder.single (.inl a₀)).le _ _ at w
      rw [ite_eq_left l] at w
      change (longOrder α Ω b).le (read (p.cutφ c start Z t)) (read (r.cutφ c' start Z (e t)))
      rw [decode_border z hx i,decode_border z hy (g.respects _ m i).1]
      exact w
    · intro Y i U t h
      change (longOrder α Ω b).le (read (c Y i)) (read (c' U t)) at h
      rw [hx,hy] at h
      exact decode_long h
    intro Y i m U t n e
    obtain ⟨u,l,k⟩ := tag Y i m U t n e
    simp only [GM19.Slice.zdata, Prod.mk.injEq, decide_eq_decide] at u
    obtain ⟨i,c,w,d⟩ := u
    exact ⟨i,c.symm,l,w.symm,fun o => ⟨d.mp o,k o (d.mp o)⟩⟩
  exact a.exists_outline hd

#print axioms back

end Rim
end Paint

end
end SCG.GMT
