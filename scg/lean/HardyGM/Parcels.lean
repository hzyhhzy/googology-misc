import HardyGM.Gather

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
variable [T2Space S] [T2Space Shat] {m : ℕ}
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

variable {W₀ W₁ : Type} [TopologicalSpace W₀] [T2Space W₀] [TopologicalSpace W₁]
  {ψ : W₀ → S} {U'' : Roster P (Place χ)}
-- Adapted from GraphMinor/GM19/Section10f.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

omit [T2Space Shat] [T2Space W₀] in
theorem parcels (C : Roster P (ColouredPainting χ)) (g : Set W₀ → Prop)
    (q : Set W₀ → Place χ → Prop) (u : CopyBound ψ m) (v : K.V.ncard ≤ n)
    (w : ∀ (y : W₀) (l : List S), l.length ≤ n → g (connectedComponent y) →
      ReadyPlaces rot (cut K (fun x : connectedComponent y => ψ x.1) l θ C
        (q (connectedComponent y))) M u₀ F) :
    ∃ B : Roster P (Place χ), ReadyPlaces rot B M u₀ (joinFee F (m*2^n)) ∧
      ∀ t z L s (y : W₀) (l : List S) (X : Place χ), g (connectedComponent y) →
        (∀ v ∈ l, v ∈ K.V) → IsCutPlace χ K (fun x : connectedComponent y => ψ x.1) l θ X →
        q (connectedComponent y) X → (C.part t z L).on s X.P → (B.part t z L).on s X := by
  have := u.finite
  let y₀ : ConnectedComponents W₀ → W₀ := fun c => (ConnectedComponents.surjective_coe c).choose
  have hy₀ : ∀ c, (ConnectedComponents.mk (y₀ c) : ConnectedComponents W₀) = c :=
    fun c => (ConnectedComponents.surjective_coe c).choose_spec
  let ι := ConnectedComponents W₀ × ↥K.finite_V.toFinset.powerset
  let J := {i : ι // g (connectedComponent (y₀ i.1))}
  let R : J → Roster P (Place χ) := fun i => cut K
    (fun x : connectedComponent (y₀ i.val.1) => ψ x.1) i.val.2.1.toList θ C
    (q (connectedComponent (y₀ i.val.1)))
  have a : K.finite_V.toFinset.card ≤ n := (ncard_eq_toFinset_card _ _).ge.trans v
  have k : Nat.card J ≤ m*2^n := by
    refine (Nat.card_le_card_of_injective (Subtype.val : J → ι) Subtype.val_injective).trans ?_
    unfold ι
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ↥K.finite_V.toFinset.powerset),
      Fintype.card_coe,Finset.card_powerset]
    exact Nat.mul_le_mul u.count (Nat.pow_le_pow_right (by decide) a)
  have l : ∀ i : J, ReadyPlaces rot (R i) M u₀ F := by
    intro i
    refine w _ _ ?_ i.property
    exact (Finset.length_toList _).le.trans
      ((Finset.card_le_card (Finset.mem_powerset.mp i.val.2.property)).trans a)
  refine ⟨joined R,ReadyPlaces.join k l,?_⟩
  intro t z L s y l X hs hl hX hQ a
  have heq : connectedComponent (y₀ (ConnectedComponents.mk y)) = connectedComponent y :=
    ConnectedComponents.coe_eq_coe.1 (hy₀ _)
  let W : Finset S := l.toFinset
  have hW : W ∈ K.finite_V.toFinset.powerset := by
    refine Finset.mem_powerset.2 fun v hv ↦ ?_
    exact K.finite_V.mem_toFinset.2 (hl v (List.mem_toFinset.1 hv))
  refine ⟨⟨(ConnectedComponents.mk y, ⟨W, hW⟩), heq.symm ▸ hs⟩, ?_, heq.symm ▸ hQ, a⟩
  · refine hX.congr ?_ fun v ↦ by simp [W]
    have h₁ : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
      ext z
      simp
    have h₂ : range (fun x : connectedComponent (y₀ (ConnectedComponents.mk y)) ↦ ψ x.1) =
        ψ '' connectedComponent (y₀ (ConnectedComponents.mk y)) := by
      ext z
      simp
    rw [h₁, h₂, heq]
end PaintCost
#print axioms PaintCost.parcels

end
end SCG.Hardy
