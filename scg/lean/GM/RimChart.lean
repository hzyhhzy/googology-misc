import GM.RimBack
import GM.FiniteChoice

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

structure Chart (cap : IsCappedSurface S Shat) (χ : ColourScheme S α)
    (Ω : QuasiOrder β) (F : Set S) (b : ℕ) where
  D : TangleDatum cap χ
  p : GM19.Slice F D
  ξ : Arrows D β
  bound : ∀ Y, (p.fr Y).ρ ≤ b
  valid : ∀ A ∈ (coverLoc p.𝒲 p.cut.finite p.cut.disj p.fr).arms, ξ A ∈ Ω.E

variable {q : α ⊕ α} {ξ : Arrows D β} {η : Arrows D' β}
  {hX : IsSurface ↥Fᶜ} {hC : ConnectedSpace ↥Fᶜ} {h : Ω.IsWQO}

variable [Nonempty ↥Fᶜ] {N V : Set ↥Fᶜ} {t : ↥Fᶜ → Option ZData}
  {x y : Chart cap χ Ω F b} {ω : Ω.IsWQO}

def Chart.view (x : Chart cap χ Ω F b) (hd : χ.IsDisjoint) := atCut hd x.p x.ξ

def cmp (hd : χ.IsDisjoint) (x y : Chart cap χ Ω F b) := outline Ω (x.view hd) (y.view hd)

def Ready (W : SCG.Upper.Family P β) (s : P.Pt) (x : Chart cap χ Ω F b) :=
  ∀ A ∈ (coverLoc x.p.𝒲 x.p.cut.finite x.p.cut.disj x.p.fr).arms, W.on s (x.ξ A)

def charts (cap : IsCappedSurface S Shat) (Ω : QuasiOrder β) (T : Palette P χ)
    (q : α ⊕ α) (A : Set (ColouredPainting χ)) (W : SCG.Upper.Family P β) (b : ℕ)
    (V : Set ↥Fᶜ) : SCG.Upper.Family P (Chart cap χ Ω F b) where
  on s x := (T.accepted A).on s x.D.P ∧ Covered x.p q ∧ Ready W s x ∧
    x.p.markN ⊆ V ∧ x.p.markZ ⊆ V
  grow e h := ⟨(T.accepted A).grow e h.1,h.2.1,fun _ k => W.grow e (h.2.2.1 _ k),h.2.2.2⟩

def aligned (N Z : Set ↥Fᶜ) (ε : Set ↥Fᶜ → Bool) (t : ↥Fᶜ → Option ZData)
    (x : Chart cap χ Ω F b) :=
  x.p.markN = N ∧ x.p.markZ = Z ∧ (∀ C ∈ cuffs ↥Fᶜ, ε C = x.p.cuffDir C) ∧
    ∀ z ∈ Z, x.p.ztag z = t z

theorem Chart.valid' (x : Chart cap χ Ω F b) :
    ∀ Y i, i < (x.p.fr Y).R.k → x.ξ ((x.p.fr Y).secArm i) ∈ Ω.E :=
  fun Y i u => x.valid _ (mem_iUnion.mpr ⟨Y,.inl ⟨i,u,rfl⟩⟩)

theorem Ready.on (e : Ready W s x) :
    ∀ Y i, i < (x.p.fr Y).R.k → W.on s (x.ξ ((x.p.fr Y).secArm i)) :=
  fun Y i u => e _ (mem_iUnion.mpr ⟨Y,.inl ⟨i,u,rfl⟩⟩)

-- Adapted from GraphMinor/GM19/Section14ae.lean (Family.exists_pair).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem make_frame (e : aligned N Z ε t x) :
    ∃ Φ : GM19.Frame ↥Fᶜ, ∀ y : Chart cap χ Ω F b, aligned N Z ε t y →
      y.p.IsCutFrame Φ Z ε := by
  have hfN : N.Finite := e.1 ▸ x.p.finite_markN
  have hsub : N ⊆ bd ↥Fᶜ := fun _ hx ↦ (x.p.markN_sub (e.1 ▸ hx)).2
  have h2 : ∀ C : cuffs ↥Fᶜ, ∃ p ∈ N ∩ C.1, ∃ q ∈ N ∩ C.1, p ≠ q := e.1 ▸ x.p.two_marks
  have hl : ∀ s₁ ∈ arcComponentsIn (bd ↥Fᶜ \ N), ∀ s₂ ∈ arcComponentsIn (bd ↥Fᶜ \ N),
      s₁ ≠ s₂ → Disjoint s₁ Z → Disjoint s₂ Z → Disjoint (tilde s₁) (tilde s₂) := by
    rw [← e.1,← e.2.1]
    exact x.p.long_disjoint
  exact ⟨cutFrame x.p.isSurface N Z ε hfN hsub h2 hl,
    fun _ u => ⟨u.1.symm,u.2.1.symm,fun _ => Iff.rfl,fun _ => rfl⟩⟩

#print axioms make_frame

end Rim
end Paint

end
end SCG.GMT
