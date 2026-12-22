import HardyGM.FlexBorderPlan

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

def sideFee (k : ℕ) (F : Fare) := bump k (bump k F)

theorem Sharp.side [WellQuasiOrderedLE Ω] (a : Sharp m F)
    (model : Rates.SurfaceBudget m X₀) (nm : n ≤ m) (code : cellCount (2*m+2) ≤ k)
    (B : ∀ x, Side X₀ C (H x))
    (p : k ≤ c) (v : Ready (sideFee k F) P M w c) (u : Funds T w c M i)
    (d : Clocked k (sideFee k F) w D time L z) (rigid : ¬A.active q)
    (sz : ∀ s x, D.on s x →
      (H x).G.vertexSet.ncard ≤ z x ∧ (H x).G.edgeSet.ncard ≤ z x)
    (scheme : ∀ s x, D.on s x → Siding.Scheme
      (T.full (time x) (L x)) (T.live (time x) (L x)) s n q (B x)) :
    Posted w c D (Records (A.sim H) time) M (i+(sideFee k F).steps)
      (fun x => (sideFee k F).gain (z x)*L x) := by
  have : WellQuasiOrderedLE (LabelOrder Ω (2*m+2)) :=
    wqo_labelOrder (inferInstance : WellQuasiOrderedLE Ω) _
  have r := u.border v.seen ((Nat.le_add_right ..).trans v.room) (code.trans p)
  have g := a.narrow (Ω := LabelOrder Ω (2*m+2)) (A := Siding.Axis A (2*m+2))
    (T := T.border (2*m+2)) X₀ model nm (fun x => (B x).Γ) (fun x => (B x).ψ (2*m+2))
    (earlier v) r d.thicken (q := (Sum.inl q : LabelOrder Ω (2*m+2))) (show ¬A.active q from rigid)
    (fun s x g => ⟨(side_count (B x)).1.trans (sz _ _ g).1,
      (side_count (B x)).2.trans (sz _ _ g).2⟩)
    (fun s x g => border_plan (d.pos x) (z x) (2*m+2) (scheme _ _ g))
    (fun x => (B x).three_connected)
  have j' : i+3+(bump k F).steps ≤ i+(sideFee k F).steps := by
    simp only [sideFee,bump]
    omega
  refine (Posted.up g j').rename id (fun _ _ h => h)
    (fun _ _ _ => (Nat.mul_assoc ..).ge) ?_
  rintro s x y _ _ (⟨t,v,g,l,e⟩|e)
  · exact Or.inl (Siding.back (B := B x) (C := B y) (A := A) (t := t)
      (fun Θ _ => model.1 Θ) l e)
  exact Or.inr e

#print axioms Sharp.side

end Flex
end
end SCG.Hardy
