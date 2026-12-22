import HardyGM.Inner

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor GraphMinor.GM19 GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM10
open GraphMinor.GM14 GraphMinor.Hypergraph Set Topology SCG.GMT.Paint
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    {β : Type} {χ : ColourScheme S β} {V : BoundFn} {a₀ b₀ c₀ : ℕ}

open SCG.GMT SCG.Upper

variable {b0 : Charge} {j : ℕ} {P : SCG.Upper.Frame j}
  {F : Family P (ColouredPainting χ)} {Y : Family P β}
  {x : ColouredPainting χ} {cap : IsCappedSurface S Shat}

def highBound (m : ℕ) (x : ColouredPainting χ) := tower paintHeight (m+x.Γ.E.ncard)

def LowTo (b0 : Charge) (cap : IsCappedSurface S Shat) (F : Family P (ColouredPainting χ))
    (b : ℕ) := ∀ m ≤ b, Paid b0 (F.subset (fun y => ¬Wide cap m y)) linear

def AfterTo (b0 : Charge) (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (F : Family P (ColouredPainting χ)) (x : ColouredPainting χ) (b : ℕ) :=
  ∀ n, 8 ≤ n → Even n → 5^(2*x.Γ.E.ncard+2)*n ≤ b →
    ∀ ω : Set S → List β, (∀ t ∈ χ.Φ.longSides, IsBorderLabels x t (ω t)) →
      (∀ t ∈ χ.Φ.longSides, (ω t).length ≤ x.Γ.E.ncard) →
      SCG.GMT.Paint.Five b0 cap hd F x n (5 ^ (2*x.Γ.E.ncard+2)*n) ω

/-- Quantitative version of GM/PaintResidual.lean. It suffices to pay for
the bounded family of cutoffs and lengths displayed in LowTo and AfterTo. -/
theorem bounded_residual {m : ℕ} (em : S ≃ₜ SurfaceModel a₀ b₀ c₀)
    (ha : a₀ ≤ m) (hb : b₀ ≤ m) (hc : c₀ ≤ m)
    (hd : χ.IsDisjoint) {A : Set (ColouredPainting χ)} (cl : Together A)
    (p : x ∈ A) (r : Rigid x) (z : Paid b0 Y χ.unionLE)
    (u : ∀ s t, F.on s t → colours Y s t)
    (e : ∀ s t, F.on s t → t ∈ A ∧ Rigid t ∧ ¬linear x t)
    (l : LowTo b0 cap F (highBound m x)) (a : AfterTo b0 cap hd F x (highBound m x)) :
    Paid b0 F linear := by
  obtain ⟨n,ω,hn,he,hb,hw,hw',b⟩ := painting_common cap em ha hb hc x
  let B := 5 ^ (2 * x.Γ.E.ncard + 2) * n
  have g : Paid b0 (F.subset (Wide cap B)) infl := by
    refine SCG.GMT.Paint.Five.high (a n hn he hb ω hw hw') hn he hw rfl z u ?_
    intro s D d
    have v := e s D.P d
    refine b D ?_ (fun h => v.2.2 (r _ h))
    rcases cl with h|⟨o,h⟩
    · exact Or.inl h
    refine Or.inr ⟨o,fun t k => h t ?_⟩
    rcases k with rfl|rfl
    · exact p
    exact v.1
  have k : Paid b0 (F.subset (Wide cap B)) linear := g.rename (f := id) (fun _ _ d => d)
    (fun s t t' d _ h => (e s t d.1).2.1 t' h)
  exact Paid.split k (l B hb) (Wide cap B) (fun _ _ d i => ⟨d,i⟩) (fun _ _ d i => ⟨d,i⟩)

#print axioms bounded_residual
end Rates

end
end SCG.Hardy
