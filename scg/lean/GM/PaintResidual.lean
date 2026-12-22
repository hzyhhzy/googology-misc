import GM.Five
import GraphMinor.GM19.Section6Two
import GraphMinor.GM19.Section15q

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

def Rigid (x : ColouredPainting χ) := ∀ y, infl x y → linear x y

-- Adapted from GraphMinor/GM19/Section6b.lean (theorem_6_1_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem rigid_radius (cap : IsCappedSurface S Shat) (χ : ColourScheme S α) :
    ∃ m, ∀ x : ColouredPainting χ, Wide cap m x → Rigid x := by
  obtain ⟨m,a⟩ := theorem_6_2_proof S Shat cap χ.isSurface
  refine ⟨m,?_⟩
  rintro x ⟨r,h,_⟩ y ⟨v,e,g⟩
  obtain ⟨v',t,_⟩ := a χ.Φ x.Γ y.Γ r x.fits y.fits h.le v e g.isInflation g.respects
  exact ⟨v',e,⟨⟨t.toIsInflation,g.respects,g.le_internal_2,g.le_internal_3,g.le_border⟩,t⟩⟩

def Low (b0 : Charge) (cap : IsCappedSurface S Shat) (F : Family P (ColouredPainting χ)) :=
  ∀ m, Paid b0 (F.subset (fun y => ¬Wide cap m y)) linear

theorem Low.sub {G : Family P (ColouredPainting χ)} (h : Low b0 cap F)
    (t : ∀ s x, G.on s x → F.on s x) : Low b0 cap G :=
  fun m => (h m).sub (fun s x e => ⟨t s x e.1,e.2⟩)

theorem Low.pull (h : Low b0 cap F) (f : Base P Q) : Low b0 cap (F.pull f) :=
  fun m => (h m).pull f

def After (b0 : Charge) (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (F : Family P (ColouredPainting χ)) (x : ColouredPainting χ) :=
  ∀ n, 8 ≤ n → Even n → ∀ ω, (∀ t ∈ χ.Φ.longSides, IsBorderLabels x t (ω t)) →
    Five b0 cap hd F x n (5 ^ (2*x.Γ.E.ncard+2)*n) ω

theorem residual (hd : χ.IsDisjoint) {A : Set (ColouredPainting χ)} (cl : IsPaintingClass χ A)
    (p : x ∈ A) (r : Rigid x) (z : Paid b0 Y χ.unionLE)
    (u : ∀ s t, F.on s t → colours Y s t)
    (e : ∀ s t, F.on s t → t ∈ A ∧ Rigid t ∧ ¬linear x t)
    (l : Low b0 cap F) (a : After b0 cap hd F x) :
    Paid b0 F linear := by
  obtain ⟨n,hn,he,ω,hw,b⟩ := theorem_15_2_proof S Shat α cap χ x
  let B := 5 ^ (2 * x.Γ.E.ncard + 2) * n
  have g : Paid b0 (F.subset (Wide cap B)) infl := by
    refine Five.high (a n hn he ω hw) hn he hw rfl z u ?_
    intro s D d
    have v := e s D.P d
    refine b D ?_ (fun h => v.2.2 (r _ h))
    rcases cl.similarly_oriented with h|⟨o,h⟩
    · exact Or.inl h
    refine Or.inr ⟨o,fun t m => h t ?_⟩
    rcases m with rfl|rfl
    · exact p
    exact v.1
  have k : Paid b0 (F.subset (Wide cap B)) linear := g.rename (f := id) (fun _ _ d => d)
    (fun s t t' d _ h => (e s t d.1).2.1 t' h)
  exact Paid.split k (l B) (Wide cap B) (fun _ _ d i => ⟨d,i⟩) (fun _ _ d i => ⟨d,i⟩)

#print axioms rigid_radius
#print axioms residual

end Paint

end
end SCG.GMT
