import GM.GateTrace
import GM.PivotTag
import GM.RimBack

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

def extend (β : Type) (rot : Pivot χ.Ω3) : Pivot (inner β χ.Ω3) :=
  rot.map Sum.inl Sum.inl_injective

omit [T2Space S] in
theorem extends_in (β : Type) (rot : Pivot χ.Ω3) :
    rot.Extends (extend (χ := χ) β rot).toMotion Sum.inl := rot.pushed Sum.inl_injective

variable {q : α ⊕ α} {ξ : Arrows D β} {η : Arrows D' β}
  {hX : IsSurface ↥Fᶜ} {hC : ConnectedSpace ↥Fᶜ} {h : Ω.IsWQO}

variable [Nonempty ↥Fᶜ]
  {hp : p.IsCutFrame Φ Z ε} {hr : r.IsCutFrame Φ Z ε}
  {cp : ∀ Y, (p.fr Y).ρ ≤ b} {cr : ∀ Y, (r.fr Y).ρ ≤ b}
  {vp : ∀ Y i, i < (p.fr Y).R.k → ξ ((p.fr Y).secArm i) ∈ Ω.E}
  {vr : ∀ Y i, i < (r.fr Y).R.k → η ((r.fr Y).secArm i) ∈ Ω.E}

variable {v : ↥Fᶜ → Set ↥Fᶜ} {e : Set ↥Fᶜ → Set ↥Fᶜ} {u : Set ↥Fᶜ → Spin}
    {c : Set ↥Fᶜ}

theorem inside (m : c ∈ (p.paint ε).E) (i : Painting.IsInternal c) :
    colour p ξ a₀ Z c = .inl (D.P.φ (p.up c)) := by
  have a := (p.internal_up ε m i).2.1 (fun _ _ => a₀) a₀ Z
  rw [GM19.Slice.cutφ,ite_eq_left i] at a
  rw [colour,ite_eq_left i,a]

theorem rot_label (m : c ∈ (p.paint ε).E) (i : Painting.IsInternal c) :
    ((extend (χ := χ) β rot).act (step u c) (colour p ξ a₀ Z c)) =
      .inl (rot.act (step u c) (D.P.φ (p.up c))) := by
  rw [inside (ε := ε) m i,(extends_in (χ := χ) β rot _).2]

theorem pass
    (g : IsColouredLinearInflation _ (Pivot.rep (χ := scheme χ p.isSurface p.connected Φ h b a₀)
      (extend (χ := χ) β rot) u (piece p ξ hp h a₀ cp vp)) (piece r η hr h a₀ cr vr) v e) :
    Trace.Pass rot u p r ε v e := by
  constructor
  · intro t m i
    let G := g.isLinear
    have j : Painting.IsInternal (e t) := LabelMap.isInternal_of_linear G m i
    have k : e t ∈ (r.paint ε).E := G.edge_mem _ m
    let p' := piece p ξ hp h a₀ cp vp
    let r' := piece r η hr h a₀ cr vr
    let n := Pivot.rep (χ := scheme χ p.isSurface p.connected Φ h b a₀)
      (extend (χ := χ) β rot) u p'
    have l : n.φ t = .inl (rot.act (step u t) (D.P.φ (p.up t))) :=
      rot_label (ε := ε) m i
    have d : r'.φ (e t) = .inl (D'.P.φ (r.up (e t))) := inside (ε := ε) k j
    have w := G.edge_size _ m
    rcases (p.paint ε).edge_shape _ m with ⟨m₂,_⟩|⟨m₃,_⟩
    · have a := n.internal_2_mem _ m i m₂
      have z := r'.internal_2_mem _ k j (w.trans m₂)
      have y := g.le_internal_2 _ m i m₂
      change (inner β χ.Ω2).le (n.φ t) (r'.φ (e t)) at y
      rw [l,d] at y
      obtain ⟨a,A,q⟩ := a
      obtain ⟨z,Z,w⟩ := z
      exact Or.inl ⟨(Sum.inl.inj (q.trans l)) ▸ A,(Sum.inl.inj (w.trans d)) ▸ Z,decode_inner y⟩
    have a := n.internal_3_mem _ m i m₃
    have z := r'.internal_3_mem _ k j (w.trans m₃)
    have y := g.le_internal_3 _ m i m₃
    change (inner β χ.Ω3).le (n.φ t) (r'.φ (e t)) at y
    rw [l,d] at y
    obtain ⟨a,A,q⟩ := a
    obtain ⟨z,Z,w⟩ := z
    exact Or.inr (Or.inl ⟨(Sum.inl.inj (q.trans l)) ▸ A,(Sum.inl.inj (w.trans d)) ▸ Z,decode_inner y⟩)
  intro t m i
  have k := g.isLinear.ends t m
  erw [γ (χ := scheme χ p.isSurface p.connected Φ h b a₀) (extend (χ := χ) β rot) u (piece p ξ hp h a₀ cp vp) t,show (piece p ξ hp h a₀ cp vp).φ t = .inl (D.P.φ (p.up t)) from inside (ε := ε) m i,
    (extends_in (χ := χ) β rot).word] at k
  exact k

#print axioms pass

end Pivot.Gate
end Paint

end
end SCG.GMT
