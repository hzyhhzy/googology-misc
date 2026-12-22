import HardyGM.FlexBorder
import HardyGM.FlexNarrow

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

theorem Clocked.thicken (a : Clocked k (bump k F) w D time L z) :
    Clocked k F w D time (fun x => weight (z x)*L x) z :=
  ⟨a.size,fun x => Nat.mul_pos (weight.pos _) (a.pos x),a.start,a.large⟩

theorem supply_border {t v : ℕ} (d : 0 < v) (z : ℕ) (x : LabelOrder Ω m)
    (h : (Halls.labels (T.full t v) m).on s x) :
    ((T.border m).full t (weight z*v)).on s x := by
  have y := weight_pad d z
  cases x with
  | inl x =>
    have a : (T.full t v).on s x := h
    exact ⟨a.1,(Nat.add_le_add a.2 (by decide : 5 ≤ 100)).trans y⟩
  | inr x =>
    have a : (T.full t v).on s x.1 := h.1
    refine ⟨a.1,?_⟩
    change max 4 (T.price (t,x.1)) + 8 + 5 ≤ weight z*v
    have := a.2
    omega

theorem border_plan {t v : ℕ} (d : 0 < v) (z K : ℕ)
    (u : Siding.Scheme (T.full t v) (T.live t v) s n q B) :
    Halls.Plan ((T.border K).full t (weight z*v)) ((T.border K).live t (weight z*v))
      s n (.inl q) B.Γ (B.ψ K) := by
  have r := u.plan K
  refine ⟨fun _ h => supply_border d z _ (r.all _ h),?_,r.rare⟩
  intro g k i
  refine (r.inner _ k i).imp id ?_
  rintro ⟨t',x,a,_,e⟩
  exact ⟨t',live_left.mpr ⟨_,⟨a.1,a.2.trans ((Nat.le_add_right ..).trans
    (weight_pad d z))⟩,e.symm⟩⟩

omit [Preorder Ω] in
theorem side_count (B : Side X₀ C R) :
    B.Γ.N.ncard ≤ R.G.vertexSet.ncard ∧ B.Γ.C.ncard ≤ R.G.edgeSet.ncard :=
  ⟨ncard_le_ncard_of_injOn B.h.node (fun a e => B.h.node_mem a e)
      B.h.node_injOn R.G.vertexSet_finite,
    ncard_le_ncard_of_injOn B.h.cell B.h.cell_bijOn.mapsTo
      B.h.cell_bijOn.injOn R.G.edgeSet_finite⟩

#print axioms border_plan
#print axioms side_count

end Flex
end
end SCG.Hardy
