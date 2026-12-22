import GM.GoodPlaces
import GraphMinor.GM19.Section15b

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

/-- One of the five ways to choose an isolating location. -/
def Repair (b0 : Charge) (hd : χ.IsDisjoint) (F : Family P (ColouredPainting χ)) (θ : ℕ)
    (test : TangleDatum cap χ → Prop) :=
  ∃ L : Family P (Place χ), Good b0 L ∧
    ∀ s (D : TangleDatum cap χ), F.on s D.P → test D →
      ∃ M : RootedLocation D.P.Γ, M.Isolates D.tb θ D.ord D.𝒯 ∧ L.on s ⟨hd,D.P,M⟩

theorem Repair.restrict {t t' : TangleDatum cap χ → Prop}
    {G : Family P (ColouredPainting χ)} (h : Repair b0 hd F θ t)
    (e : ∀ s x, G.on s x → F.on s x) (u : ∀ D, t' D → t D) :
    Repair b0 hd G θ t' := by
  obtain ⟨L,g,d⟩ := h
  exact ⟨L,g,fun s D a b => d s D (e _ _ a) (u _ b)⟩

theorem Repair.pull {t : TangleDatum cap χ → Prop}
    (h : Repair b0 hd F θ t) (f : Base P Q) : Repair b0 hd (F.pull f) θ t := by
  obtain ⟨L,g,d⟩ := h
  exact ⟨L.pull f,g.pull f,fun s D a => d (f.atP s) D a⟩

variable [T2Space S] [T2Space Shat]

def repFlaw (n : ℕ) (D : TangleDatum cap χ) :=
  (n : ℕ∞) ≤ Painting.rep D.rad ∧ n ≤ D.ord ∧ D.rep < n ∧
    ((n + 2 : ℕ) : ℕ∞) ≤ 2 * Painting.dist D.rad

def distanceFlaw (a : ℕ) (D : TangleDatum cap χ) := D.IsFlawedInDistance (a+1)
def freedomFlaw (a : ℕ) (D : TangleDatum cap χ) := D.IsFlawedInFreedom a
def sideFlaw (side : Set S) (n : ℕ) (v : List α) (D : TangleDatum cap χ) :=
  D.IsFlawedOnSide side n v
def internalFlaw (m n k : ℕ) (a : α) (D : TangleDatum cap χ) :=
  D.IsFlawedInternally m n k a

/-- The rank assumptions needed for the first-painting step. -/
structure Five (b0 : Charge) (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (F : Family P (ColouredPainting χ)) (x : ColouredPainting χ)
    (n B : ℕ) (ω : Set S → List α) : Prop where
  rep : Repair b0 hd F (B+1) (repFlaw (cap := cap) (B+1))
  dist : ∀ a, Repair b0 hd F (a+1+1) (distanceFlaw (cap := cap) a)
  free : ∀ a, Repair b0 hd F (a+1) (freedomFlaw (cap := cap) a)
  side : ∀ t ∈ χ.Φ.longSides, Repair b0 hd F (((ω t).length+1)*(n/2))
    (sideFlaw (cap := cap) t (n/2) (ω t))
  inside : ∀ e ∈ x.Γ.E, Painting.IsInternal e →
    Repair b0 hd F (4*n*5^(2*x.Γ.E.ncard)+3)
      (internalFlaw (cap := cap) x.Γ.E.ncard n (tilde e).ncard (x.φ e))

def missed (cap : IsCappedSurface S Shat) (x : ColouredPainting χ)
    (n : ℕ) (ω : Set S → List α) (D : TangleDatum cap χ) :=
  3 * n < 2 * D.rep →
    (∃ r₁ ∈ D.rad.poles, ∃ r₂ ∈ D.rad.poles, r₁ ≠ r₂ ∧ D.vDist r₁ r₂ ≤ n) ∨
    (∃ G : GM19.Drawing Shat, G.IsCircuitOf D.rad.G ∧ G.E.ncard ≤ 2 * n ∧
      ((∃ t ∈ χ.Φ.longSides, cap.emb '' t ⊆ D.ins G) ∨
        G.E.ncard < 2 * ((cap.emb '' χ.Φ.V) ∩ D.ins G).ncard)) ∨
    (∃ t ∈ χ.Φ.longSides, D.NoSideMatch t (n/2) (ω t)) ∨
    (∃ e ∈ x.Γ.E, Painting.IsInternal e ∧
      D.NoInternalMatch x.Γ.E.ncard n (tilde e).ncard (x.φ e))

#print axioms Repair.pull

end Paint

end
end SCG.GMT
