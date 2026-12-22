import HardyGM.RimWallet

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
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice Set
variable {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

open GraphMinor.GM10
variable {B : ℕ} {ω : Set S → List α}
  {test : TangleDatum cap χ → Prop}

variable {mask : Set S → Prop}

open Rates
variable {a₀ b₀ c₀ : ℕ} {triples : Bool} {y : ColouredPainting χ}
  {U' : Fare} {C₀ : Roster P (ColouredPainting χ)}

variable {A₁ A₂ : Amplifier} {F' Z : ℕ → Fare}
  {τ : StepRate} {W W' : Load} {ν : ℕ}


variable {A₀ : Set (ColouredPainting χ)} {a b d₁ d₂ : O} {i₀ r₀ : ℕ}
  {u : Amplifier} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

variable {D₀ : Wallet P χ} {L₀ : Slots P χ.Φ.longSides}
  {ℓ : ℕ}

variable {b₁ : Charge}

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {L' : Slots P χ'.Φ.longSides} {L₁ : Slots P χ.Φ.longSides}

open GM19.TangleDatum
variable [T2Space S] [T2Space Shat] {F₀ : Set S} {Φ₀ : GM19.Frame ↥F₀ᶜ}
  {N₀ Z₀ V₀ : Set ↥F₀ᶜ} {ε : Set ↥F₀ᶜ → Bool}
  {tag₀ : ↥F₀ᶜ → Option ZData}
  {token : α ⊕ α} {D₁ : TangleDatum cap χ} {ξ : Rim.Arrows D₁ β}
  {R₀ : GM19.Slice F₀ D₁} {hX : IsSurface ↥F₀ᶜ} {hC : ConnectedSpace ↥F₀ᶜ}
  {hπ : π.IsWQO} {badge : α} {B₀ : ℕ}

omit [TopologicalSpace S] [T2Space S] in
theorem singleSheet (F : Set S) : SheetBound (Subtype.val : ↥F → S) 1 := by
  intro A f
  refine ⟨f.preimage Subtype.val_injective.injOn,?_⟩
  rw [Nat.mul_one]
  exact ncard_le_ncard_of_injOn Subtype.val (fun _ h => h) Subtype.val_injective.injOn f

theorem inner_fields (p : GM19.Slice F₀ D₁) (v : sizeAt n D₁.P) :
    p.K.V.ncard ≤ n ∧ sizeAt n p.Q := by
  have h := Wallet.aligned_size v ⟨_,p.hf.symm,p.isImage⟩
  refine ⟨(ncard_le_ncard ?_ p.Q.Γ.finite_V).trans h.1,h⟩
  rw [p.K_V]
  rintro _ ⟨x,g,rfl⟩
  exact p.mem_QV.mpr g.1

variable [Nonempty ↥F₀ᶜ]

theorem piece_size (p : GM19.Slice F₀ D₁) (v : sizeAt n D₁.P)
    (hf : p.IsCutFrame Φ₀ Z₀ ε) (cp : ∀ Y, (p.fr Y).ρ ≤ B₀)
    (vp : ∀ Y i, i < (p.fr Y).R.k → ξ ((p.fr Y).secArm i) ∈ π.E) :
    sizeAt (3*n) (Rim.piece p ξ hf hπ badge cp vp) := by
  obtain ⟨v₀,v₁,v₂⟩ := inner_fields p v
  have h := singleSheet F₀ᶜ
  refine ⟨(h.union p.Q.Γ.finite_V p.K.finite_V).trans ?_, (pulled_edges h p.fd).trans ?_⟩
  · omega
  omega

end PaintCost
#print axioms PaintCost.piece_size

end
end SCG.Hardy
