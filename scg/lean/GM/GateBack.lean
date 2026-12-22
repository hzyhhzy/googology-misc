import GM.GatePass

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
open SCG.Buchholz Topology GM10 GM11 GM19.TangleDatum
namespace Pivot.Gate
open Rim
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] [T2Space S] [T2Space Shat]
  {α β I : Type} {χ : ColourScheme S α} {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {Ω : QuasiOrder β} {A : Set (ColouredPainting χ)}
  {D D' : TangleDatum cap χ} {F : Set S} {Z : Set ↥Fᶜ} {Φ : GM19.Frame ↥Fᶜ}
  {ε : Set ↥Fᶜ → Bool} {p : GM19.Slice F D} {r : GM19.Slice F D'}
  {b n : ℕ} {W : SCG.Upper.Family P β} {a₀ : α} {s : P.Pt}
  {T : Palette P χ} {d : O}

variable {rot : Pivot χ.Ω3}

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
theorem back [Infinite α]
    (dp : ∀ C ∈ cuffs ↥Fᶜ, ε C = p.cuffDir C)
    (dr : ∀ C ∈ cuffs ↥Fᶜ, ε C = r.cuffDir C)
    (tag : Special Ω p r ξ η)
    (l : Pivot.flex (χ := scheme χ p.isSurface p.connected Φ h b a₀)
      (extend (χ := χ) β rot) (piece p ξ hp h a₀ cp vp) (piece r η hr h a₀ cr vr))
    (hd : χ.IsDisjoint) : rot.outline Ω (atCut hd p ξ) (atCut hd r η) := by
  obtain ⟨u,v,e,g⟩ := l
  obtain ⟨read,start,c,c',z,hx,hy⟩ := local_encoding p r ξ η a₀
  let Ωc := (longOrder α Ω b).comap read
  have a : Trace p r ε Φ Z v e Ω ξ η c c' start Ωc := by
    refine ⟨hp,hr,p.march_arc dp,r.march_arc dr,flow g,g.respects,?_,?_,?_,?_⟩
    · intro w a
      exact mem_σv_of_frame p.isSurface (Pivot.rep
        (χ := scheme χ p.isSurface p.connected Φ h b a₀)
        (extend (χ := χ) β rot) u (piece p ξ hp h a₀ cp vp)).fits
        (r.paint_fits hr) g.isInflation g.respects (hp.V_eq ▸ a)
    · intro t m i R a l hR
      have w := g.le_border _ m R a ⟨i,hR⟩
      change (if Φ.isLong R then longOrder α Ω b else QuasiOrder.single (.inl a₀)).le _ _ at w
      rw [ite_eq_left l] at w
      change (longOrder α Ω b).le (read (p.cutφ c start Z t)) (read (r.cutφ c' start Z (e t)))
      rw [decode_border z hx i,decode_border z hy (g.respects _ m i).1]
      have q := ((p.paint ε).border_edge _ m i).1
      erw [φ (χ := scheme χ p.isSurface p.connected Φ h b a₀)
        (extend (χ := χ) β rot) u (piece p ξ hp h a₀ cp vp) t,
        skip _ q, (extend (χ := χ) β rot).one] at w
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
  exact ⟨_,a.exists_outline (pass g) hd⟩

#print axioms back

end Pivot.Gate
end Paint

end
end SCG.GMT
