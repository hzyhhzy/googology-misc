import HardyGM.FlexHall
import HardyGM.FlexGather

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

variable {X₀ : GradedSurface} {S : Type} [TopologicalSpace S]
  {C : CuffParam X₀.S} {R : Patchwork Ω α β} {B : Side X₀ C R}
  {Γ : I → GM20.Painting S} {φ : I → Set S → Ω}
  {g : ℕ → ℕ} {N : ℕ}

def site (X : GradedSurface) (N z : ℕ) : Set (Form α β) :=
  {W ∈ SurfaceSet X N |
    W.base.G.vertexSet.ncard ≤ z ∧ W.base.G.edgeSet.ncard ≤ z}

theorem Sharp.site_test (a : Sharp m F)
    (model : Rates.SurfaceBudget m X₀) (nm : N+n+1 ≤ m) (code : cellCount (2*m+2) ≤ k) :
    Test (site (α := α) (β := β) X₀ N) k n (hallFee k F) := by
  constructor
  intro j P Ω I o w A T D M₀ W₀ c₀ i₀ time L₀ z₀ h₀ v₀ a₀ d₀ G M u c
  obtain ⟨-,-,harc⟩ := cuff_statement.{0} X₀.S X₀.isSurface
  have hF : ∀ Θ ∈ cuffs X₀.S, Nonempty (Circle ≃ₜ Θ) := fun Θ hΘ => harc Θ hΘ
  let C : CuffParam X₀.S := fun Θ hΘ => (hF Θ hΘ).some
  let R := fun x => atFee (G x) (L₀ x)
  have sz : ∀ s x, D.on s x →
      (R x).G.vertexSet.ncard ≤ z₀ x ∧ (R x).G.edgeSet.ncard ≤ z₀ x := by
    intro s x d
    obtain ⟨W,⟨_,p,l⟩,r,_⟩ := c s x d
    rw [← r.G_eq] at p l
    exact ⟨p,l⟩
  have shape : ∀ s x, D.on s x → Marked.Fits (SurfaceSet X₀ N) n (R x) (M x) := by
    intro s x d
    obtain ⟨B,⟨m,_⟩,r,b⟩ := c s x d
    exact ⟨B,m,r.trans (isCompletionOf_relabel (G x) _),b⟩
  have d := a.hall (H := R) (J₀ := M) model nm code C h₀ v₀ a₀.annotate d₀ rfl
    sz (fun s x b => good_tag (u s x b)) shape
  exact d.rename id (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ h => Or.imp untag_match id h)

theorem Sharp.gathered_test {S : Set GradedSurface} {θ K : ℕ}
    (a : Sharp m F) (f : S.Finite) (b : S.ncard ≤ k)
    (model : ∀ X ∈ S, Rates.SurfaceBudget m X)
    (nm : (2*θ+K)+n+1 ≤ m) (code : cellCount (2*m+2) ≤ k) :
    Test (gathered (α := α) (β := β) S θ K) k n (bump k (hallFee k F)) := by
  have : Finite S := f.to_subtype
  let v := (Finite.equivFin S).symm
  apply Test.tile (B := Fin (Nat.card S)) (fun i => site (v i).val (2*θ+K))
    (by rwa [Nat.card_fin,Nat.card_coe_set_eq])
    (fun i => a.site_test (model _ (v i).property) nm code)
  rintro z W ⟨u,d,e,_⟩
  obtain ⟨X,h,q⟩ := mem_iUnion₂.mp u
  obtain ⟨i,u⟩ := v.surjective ⟨X,h⟩
  refine ⟨i,?_⟩
  rw [u]
  exact ⟨q,d,e⟩

#print axioms Sharp.gathered_test

end Flex
end
end SCG.Hardy
