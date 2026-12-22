import HardyGM.FlexCompress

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

theorem Sharp.narrow [WellQuasiOrderedLE Ω] (a : Sharp m F)
    (X : GradedSurface) (model : Rates.SurfaceBudget m X) (nm : n ≤ m)
    (Γ : I → GM20.Painting X.S) (φ : I → Set X.S → Ω)
    (v : Ready (bump k F) P M w c) (u : Funds T w c M i)
    (d : Clocked k (bump k F) w D time L z) (rigid : ¬A.active q)
    (sz : ∀ s x, D.on s x → (Γ x).N.ncard ≤ z x ∧ (Γ x).C.ncard ≤ z x)
    (scheme : ∀ s x, D.on s x → Halls.Plan
      (T.full (time x) (L x)) (T.live (time x) (L x)) s n q (Γ x) (φ x))
    (l : ∀ x, (Γ x).IsThreeConnected) :
    Posted w c D (Records (Halls.loose A Γ φ) time) M (i+(bump k F).steps)
      (fun x => (bump k F).gain (z x)*L x) := by
  obtain ⟨_,a₀,b₀,c₀,r,s,t,h⟩ := model
  have y := a.compress X.isSurface X.connected r s t nm h (earlier v) u d.prior rigid sz scheme l
  have : T2Space X.S := X.isSurface.2.1
  have : Nonempty X.S := X.connected.toNonempty
  have t : 1 ≤ c := by have := v.start; omega
  let E := D.subset (fun x => ¬(Γ x).C.Nonempty)
  have e := vacant (D := E) (A := A) (φ := φ) (time := time) (i := i)
    v.seen (enough v) t (fun _ _ h => (sz _ _ h.1).1) (fun _ _ h => h.2)
  have dim : j ≤ w.top := (Nat.le_succ _).trans (enough v)
  let R := i+F.steps+4
  have a' : i+F.steps ≤ R := Nat.le_add_right ..
  have b' : i+4 ≤ R := Nat.add_le_add_right (Nat.le_add_right ..) _
  refine Posted.up (Posted.alternative v.seen dim (Posted.up y a') (Posted.up e b') ?_ ?_ ?_)
    (by unfold R; simp only [bump]; omega)
  · intro s x h
    exact Or.imp (fun l => ⟨h,l⟩) (fun l => ⟨h,l⟩) (Classical.em _)
  · intro x
    exact (Nat.add_le_add_left (by decide : 5 ≤ 100) _).trans (surplus F (d.pos _) _)
  intro x
  have a := weight_bound (z x)
  have b := Nat.le_mul_of_pos_left (weight (z x)) (F.gain.pos (z x))
  change _ ≤ F.gain (z x)*weight (z x)*L x
  exact le_trans (by omega : _ ≤ F.gain (z x)*weight (z x))
    (Nat.le_mul_of_pos_right _ (d.pos _))

#print axioms Sharp.narrow

end Flex
end
end SCG.Hardy
