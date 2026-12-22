import HardyGM.BareNote

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint SCG.GMT.Paint.Bare Set TreesOf Costs PaintCost
namespace BareRate
variable {S I Ω : Type} [Preorder Ω] [TopologicalSpace S]
  {hS : IsSurface S} {hc : ConnectedSpace S} {Φ : GM19.Frame S}
  {Γ Γ' : GM19.Painting S} {A : Motion Ω} {q₀ : Ω} {w : Lane} {m : ℕ}
  {Y U : Family P (Stamped Ω)} {value h₀ : Stamped Ω → ℕ}
  {D : Family P I} {time L z : I → ℕ} {F : Fare}

open Wallet
variable {G : ℕ → Fare} {fixed : Bool}
  {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}

open Rates.Features
variable [WellQuasiOrderedLE Ω] {gain : I → ℕ}

-- Adapted from GraphMinor/GM19/Section2Proved.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Uses the pairwise implication from GM/ThinPull, preserving the short-side data.
theorem pull (b : A.Compatible (· ≤ ·)) (hS : IsSurface S) (hc : ConnectedSpace S)
    (v : Shown P M w.start c) (l : j ≤ w.top) (y : 2 ≤ c)
    (p : Posted w c Y (Stamped.rel (· ≤ ·)) M i value)
    (Γ Γ' : I → GM19.Painting S) (φ : I → Set S → Ω)
    (u : ∀ s x, D.on s x → ∀ e ∈ (Γ x).E, Y.on s (time x,φ x e) ∧
      max (value (time x,φ x e)) 4 + 8 ≤ gain x)
    (h : I → S ≃ₜ S) (a : I → Set S → Set S) (x₀ : Ω)
    (T : ∀ i, IsThinning Φ (Γ i) (h i) (Γ' i) (a i))
    (z : Posted w c D (Records (fun x y =>
      Pivot.flex (χ := thinScheme hS hc Φ x₀) (axis b)
        (thinPainting (T x) hS hc (φ x) x₀) (thinPainting (T y) hS hc (φ y) x₀)) time) M n gain)
    (k : i+2 ≤ n) (r : Φ.V.ncard ≤ m) :
    Posted w c D (Records (Paint.Bare.loose A Γ φ) time) M (n+m)
      (fun x => gain x+8*m) := by
  have : T2Space S := hS.2.1
  have : Finite Φ.shortSides := (Φ.finite_sides.subset (fun _ h => h.1) :
    Φ.shortSides.Finite).to_subtype
  have size : Nat.card Φ.shortSides ≤ m := by
    rw [Nat.card_coe_set_eq]
    exact (ncard_le_ncard (s := Φ.shortSides) (fun _ h => h.1) Φ.finite_sides).trans
      ((perimeter hS Φ).2.1.le.trans r)
  choose e he hEt using fun i (t : Φ.shortSides) => (T i).short t.1 t.2
  refine notes v l y p z k size (fun i t => φ i (e i t))
    (fun i t => (Γ' i).γ t.1 = ((Γ i).γ (e i t)).map (h i))
    (fun s i d t => u _ _ d _ (he i t)) ?_
  rintro i k ⟨w,l⟩ m
  obtain ⟨v,g,f⟩ := aligned_roll b w (T i) hS hc (φ i) x₀ l
  refine ⟨w ∘ a i,exists_pull (φ₁ := act A (w ∘ a i) (φ i)) (φ₂ := φ k)
    (x₀ := x₀) hS hc (rotated b w (T i) hS hc (φ i) x₀) (T k) ?_ f⟩
  intro t ht e₁ _ e₂ _ h₁ h₂
  let r : Φ.shortSides := ⟨t,ht⟩
  obtain rfl : e₁ = e i r := image_injective.2 (h i).injective (h₁.trans (hEt i r).symm)
  obtain rfl : e₂ = e k r := image_injective.2 (h k).injective (h₂.trans (hEt k r).symm)
  have h₂' : (tilde t).ncard = 2 := (Φ.side_shape _ ht.1).1
  have n : (tilde (e i r)).ncard = 2 := by
    rw [← ncard_tilde_image (h i), hEt i r]
    exact h₂'
  rw [act_two _ _ _ n,rotate_two _ _ _ _ _ _ _ h₂',roll_two _ _ _ _ n]
  exact ⟨(m r).1,iff_of_eq (m r).2⟩

end BareRate
#print axioms BareRate.pull

end
end SCG.Hardy
