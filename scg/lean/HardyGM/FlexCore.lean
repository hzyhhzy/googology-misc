import HardyGM.FlexIsolate
import HardyGM.FlexBranch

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

def outerFee (k θ : ℕ) (F : Fare) :=
  tangleFee (heartFee k θ F) (θ^2)

theorem outer_uniform {K T : ℕ → ℕ} {G : ℕ → Fare} (k : Tame K)
    (t : Tame T) (g : Costs.Uniform G) :
    Costs.Uniform (fun p => outerFee (K p) (T p) (G p)) :=
  (roster_uniform k (plan_uniform k t g)).tangles (t.pow (Tame.const 2))

theorem flexible_rate
    (hθ : 1 ≤ θ) (fin : S.Finite) (shell : Shells p θ S)
    (r : allowance θ ≤ k) (u : Test (gathered (α := ℕ) (β := Option ℕ) S θ (K+1)) k
      (exceptions θ) F) :
    Branch p (fun x => (Ink.rigid x).ncard ≤ K) (outerFee k θ F) := by
  intro j l P Y M L y
  let G := outerFee k θ F
  let B := Ink.prepared Y K
  have e := Core.input G l y
  have a : Budgeted (Core.lane G) (Core.seed G) patch B M 2
      (Core.labels Y) (Core.price L) (G.initial (Core.lane G).top)
      peak (fun x => 9*L (peak x)) (Core.size G ∘ peak) :=
    ⟨e.paid,fun _ _ h => e.used _ _ h.1,e.pos,fun _ _ h => e.size _ _ h.1⟩
  have d : Carried (inheritance Y M L) (OrderIso.refl (Ink p)).toOrderEmbedding patch B
      M peak (fun x => 9*L (peak x)) (Core.size G ∘ peak) := by
    have t := (Core.carried Y M L G).sub (Y := B) (fun _ _ h => h.1)
    exact ⟨t.funds,t.size,t.price,t.label⟩
  have v := Costs.tangles (hθ.trans (Nat.le_self_pow two_ne_zero _))
    (Ink.compat p) (fun _ => inferInstance) (fun _ => places_static fin)
    (places_price r u l y) (Core.ready G l M)
    ⟨show apex ≤ (Core.lane G).step 2 from
      (Core.lane G).monotone (Nat.zero_le _),Nat.zero_le _⟩ a d
    (fun _ x _ => core_root x) (fun _ x _ => patch_robust x)
    (fun _ _ h => places_isolated hθ shell L G h)
  have w := (Core.lane G).before (2+G.steps)
  refine (v.enlarge w.le le_rfl).represent
    (fun x b => ∃ d : x.Display, b = d.adjust) ?_ ?_
  · rintro s x ⟨h,k⟩
    obtain ⟨d,v⟩ := Ink.pick_labels h k
    refine ⟨_,⟨d.active_adjust h,v⟩,⟨d,rfl⟩,?_⟩
    exact (Nat.mul_assoc (G.gain (Core.size G (peak x))) 9 (L (peak x))).ge
  rintro x y _ _ ⟨d,rfl⟩ ⟨b,rfl⟩ z
  exact Or.imp (fun e => d.recover (Ink.exchange e)) id z

theorem nonplanar_rate
    (hθ : 1 ≤ θ) (fin : S.Finite) (shell : Shells p θ S)
    (r : allowance θ ≤ k) (u : Test (gathered (α := ℕ) (β := Option ℕ) S θ 3) k
      (exceptions θ) F) :
    Branch p (fun x => ¬GMT.planar x) (outerFee k θ F) :=
  Branch.sub (flexible_rate (K := 2) hθ fin shell r u) (fun _ a => GMT.nonplanar a)

#print axioms outer_uniform
#print axioms nonplanar_rate

end Flex
end
end SCG.Hardy
