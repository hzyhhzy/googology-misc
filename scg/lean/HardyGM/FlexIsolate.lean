import HardyGM.FlexInk
import HardyGM.FlexTransit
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

open LargeCore
variable {p θ K : ℕ} {S : Set GradedSurface} {Y₀ : Family P (CutNode p)}
  {L₀ : Envelope} {x₀ : LargeCore p}

def cores (S : Set GradedSurface) (θ K : ℕ) :=
  result (gathered (α := ℕ) (β := Option ℕ) S θ (K+1)) θ

theorem cores_mono : Monotone (cores S θ K) := result_mono gathered_mono

def places (S : Set GradedSurface) (θ K : ℕ)
    (Y : Family P (CutNode p)) (L : Envelope) :=
  roster (cores S θ K) cores_mono (liveInk Y) (Core.price L)

theorem places_static (sf : S.Finite) :
    WellBehaved (support (places S θ K Y₀ L₀).all) :=
  roster_static cores_mono (result_rated (gathered_rated sf))

theorem core_root (x : LargeCore p) : IsRootless (patch x) := by
  ext v
  change v ∈ ([] : List ℕ) ↔ v ∈ (∅ : Set ℕ)
  simp

theorem places_isolated (l : 1 ≤ θ) (shell : Shells p θ S) (L : Envelope) (F : Fare)
    (d : (Ink.prepared Y₀ K).on s x₀) :
    GMT.isolated ((places S θ K Y₀ L).part (peak x₀)
      (Core.size F (peak x₀)) (9*L (peak x₀))) (θ^2) s (patch x₀) := by
  let z := Core.size F (peak x₀)
  obtain ⟨u,v⟩ := Core.cardinal x₀
  have size : Within (plain x₀).G (Costs.stretch z) :=
    ⟨z,u.trans (Nat.le_add_left ..),
      (v.trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 3))).trans
        (Nat.le_add_left ..),stretch_le z⟩
  obtain ⟨Hot,cold,g⟩ := live_ready L d
  have e := gathered_at shell x₀ size cold
  have j : ∀ v ∈ (plain x₀).G.vertexSet, ∃ f, (plain x₀).G.Inc f v := by
    rintro v ⟨i,k,rfl⟩
    exact ⟨key i,i,k,rfl,rfl⟩
  have a := capture_at (gathered S θ (K+1)) l _ (plain x₀) Hot
    (fun e => (plate x₀).free e) (core_root x₀) (patch_robust x₀).isRemovable
    ⟨_,(plate x₀).edge none⟩ (Cells.sparse _ _) j size e
  exact a.isolated g rfl (plate x₀).free

def inheritance (Y : Family P (CutNode p)) (M : P.Pt → ℕ) (L : Envelope) :=
  { Core.origin Y M L with credit := ⟨apex,0⟩ }

def heartFee (k θ : ℕ) (F : Fare) := rosterFee k (planFee k θ F)

theorem places_price
    (r : allowance θ ≤ k) (u : Test (gathered (α := ℕ) (β := Option ℕ) S θ (K+1)) k
      (exceptions θ) F)
    (l : j ≤ 3) (y : Rooted Y₀ CutNode.rel M (chargeAt CutNode.size L₀)) :
    Price (inheritance Y₀ M L₀) (Ink.action p) (places S θ K Y₀ L₀) True (heartFee k θ F) :=
  (gathered_test r u).toPrice cores_mono le_rfl (live_bound l y)

#print axioms places_price
#print axioms places_static
#print axioms places_isolated

end Flex
end
end SCG.Hardy
