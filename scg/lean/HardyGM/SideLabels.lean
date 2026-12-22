import HardyGM.FreeRepair
import GM.PivotSide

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

variable {l : List S} {Γ : GM19.Painting S} {hf : IsFeature χ.Φ K}
  {d₀ : FrameData χ.Φ Γ K ψ} {q₀ : ColouredPainting χ → Prop}

variable {Kc : GM19.Drawing S}
open GMT.Paint.Pivot

variable {side : Set S} {ω' : List α} {c' : Set W₀}
  {lab : Set W₀ → Option α}

omit [T2Space S] [T2Space Shat] [T2Space W₀] in
theorem label_count (h : (sidesOver χ K ψ side c').Finite)
    (u : ω'.length ≤ n) (v : (sidesOver χ K ψ side c').ncard ≤ m) :
    Nat.card {lab | IsSideLabelling χ K ψ side ω' c' lab} ≤ (n+1)^m := by
  let A := sidesOver χ K ψ side c'
  let B := {lab | IsSideLabelling χ K ψ side ω' c' lab}
  have : Finite A := h.to_subtype
  have : ∀ b : B, ∀ r : A, ∃ i : ω'.toFinset, b.val r.val = some i.val := by
    intro b r
    obtain ⟨w,a,e⟩ := (b.property r.val).1 r.property
    exact ⟨⟨w,List.mem_toFinset.mpr a⟩,e⟩
  choose f w using this
  have i : Function.Injective f := by
    intro b d e
    ext R
    by_cases a : R ∈ A
    · rw [w b ⟨R,a⟩,w d ⟨R,a⟩,e]
    rw [(b.property R).2 a,(d.property R).2 a]
  refine (Nat.card_le_card_of_injective f i).trans ?_
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥ω'.toFinset),Fintype.card_coe,
    Nat.card_coe_set_eq]
  exact (Nat.pow_le_pow_left (ω'.toFinset_card_le.trans (u.trans (Nat.le_succ n))) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) v)

omit [T2Space Shat] in
theorem side_count [Nonempty α] (hF : IsFeature χ.Φ K) (size : K.V.ncard ≤ k)
    (v : χ.Φ.V.ncard ≤ n)
    (b : CopyBound ψ m) (d : FrameData χ.Φ Γ K (fun x : c' => ψ x.1)) :
    (sidesOver χ K ψ side c').ncard ≤ (n+k)*m := by
  let a := Classical.arbitrary α
  let flip : Set c' → Bool := fun _ => false
  let Ψ := (fragScheme χ a d hF flip).Φ
  have r : sidesOver χ K ψ side c' ⊆ Ψ.sides := fun _ e => e.1
  exact (ncard_le_ncard r Ψ.finite_sides).trans
    ((frame_count (a := a) (b.uniform c') d hF flip).2.2.1.trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add v size)))

end PaintCost
#print axioms PaintCost.label_count
#print axioms PaintCost.side_count

end
end SCG.Hardy
