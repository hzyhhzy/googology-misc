import GM.Outside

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

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

variable [T2Space S] [T2Space Shat]

open GM19.TangleDatum
variable {D₀ : TangleDatum cap χ} {m a : ℕ} {q r : α} {c c' : Set S}

def trios (x : ColouredPainting χ) : Set (Set S) :=
  {e | e ∈ x.Γ.E ∧ Painting.IsInternal e ∧ (tilde e).ncard = 3}

instance (x : ColouredPainting χ) : Finite (trios x) :=
  Set.Finite.to_subtype (show (trios x).Finite from
    x.Γ.finite_edges.subset (fun _ m => m.1))

def samePairs (x y : ColouredPainting χ) : Prop :=
  ∀ e ∈ x.Γ.E, Painting.IsInternal e → (tilde e).ncard = 2 →
  ∀ f ∈ y.Γ.E, Painting.IsInternal f → (tilde f).ncard = 2 → χ.Ω2.le (x.φ e) (y.φ f)

def lost (cap : IsCappedSurface S Shat) (x : ColouredPainting χ) (n : ℕ)
    (D : TangleDatum cap χ) :=
  ∃ e ∈ trios x, D.NoInternalMatch x.Γ.E.ncard n 3 (x.φ e)

omit [T2Space S] in
theorem side_larger {side : Set S} {v : List α} (w : D₀.NoSideMatch side n v) (l : n ≤ m) :
    D₀.NoSideMatch side m v := by
  rintro p i c t g z ⟨f,a,b,e,u,x,y⟩
  exact w p i c t g z ⟨f,a,b,e,u,fun i j h => l.trans_lt (x i j h),
    fun i s a b => l.trans_lt (y i s a b)⟩

theorem trio_loss (w : missed cap x n ω D₀)
    (p : (trios x).Nonempty) (z : Companions D₀.P.Γ)
    (a : samePairs x D₀.P) :
    missedWith cap (lost cap x (n+12)) (n+12) ω D₀ := by
  intro v
  rcases w (by omega) with ⟨r,i,t,j,e,k⟩|⟨G,c,d,u⟩|⟨s,g,o⟩|⟨f,i,j,o⟩
  · exact Or.inl ⟨r,i,t,j,e,by omega⟩
  · exact Or.inr (Or.inl ⟨G,c,by omega,u⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s,g,side_larger o (by omega)⟩))
  refine Or.inr (Or.inr (Or.inr ?_))
  rcases x.Γ.size_cases i with h|h <;> rw [h] at o
  · obtain ⟨e,b⟩ := p
    exact ⟨e,b,missing_three (by omega) z (a _ i j h) o _⟩
  refine ⟨f,⟨i,j,h⟩,?_⟩
  rintro ⟨e,r,t,q⟩
  exact o ⟨e,r,fun i j l => lt_trans (by omega) (t i j l),
    fun i z u => lt_trans (by omega) (q i z u)⟩

#print axioms trio_loss

end Paint

end
end SCG.GMT
