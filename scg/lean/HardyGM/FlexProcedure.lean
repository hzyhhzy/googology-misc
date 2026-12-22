import HardyGM.FlexHearts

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

def planOne (𝓕 : ℕ → Set (Form α β)) (θ z : ℕ) :=
  {W ∈ Marked.chains (Marked.restore (𝓕 z) θ) (θ^2) | W.base.IsRemovable}

def planTwo (𝓕 : ℕ → Set (Form α β)) (θ z : ℕ) :=
  {W ∈ splitAt (planOne 𝓕 θ) (2*θ^2+1) z | IsActive W.base}

def result (𝓕 : ℕ → Set (Form α β)) (θ z : ℕ) :=
  Marked.trimmed (planTwo 𝓕 θ z) θ (θ^2)

def exceptions (θ : ℕ) := (2*θ^2+1 + θ^2) + θ^2

def planFee (k θ : ℕ) (F : Fare) :=
  trimFee k θ (θ^2) (bump k (repeatFee k (repeatFee k F (2*θ+1)) (θ^2+1)))

def allowance (θ : ℕ) :=
  let x := θ+θ+θ^2
  x + 2 + codeCount x

theorem allowance_tame : Tame allowance := by
  have u := (Tame.var.add Tame.var).add (Tame.var.pow (Tame.const 2))
  exact (u.add (Tame.const 2)).add (code_tame.comp u)

theorem plan_uniform {K N : ℕ → ℕ} {G : ℕ → Fare} (k : Tame K) (n : Tame N)
    (h : Costs.Uniform G) :
    Costs.Uniform (fun p => planFee (K p) (N p) (G p)) :=
  trim_uniform k n (n.pow (Tame.const 2)) (bump_uniform k
    (repeat_uniform k ((n.pow (Tame.const 2)).add (Tame.const 1))
      (repeat_uniform k (((Tame.const 2).mul n).add (Tame.const 1)) h)))

theorem plan_test {θ : ℕ} (cap : MarchCap 𝓕 θ) (root : RootCap 𝓕 θ)
    (v : allowance θ ≤ k) (h : Test 𝓕 k (exceptions θ) F) :
    Test (result 𝓕 θ) k 0 (planFee k θ F) := by
  simp only [allowance] at v
  have e : codeCount (θ+θ+θ^2) ≤ k := by omega
  have a : MarchCap (planOne 𝓕 θ) (θ+θ+θ^2) := fun z _ u =>
    (cap.restore θ).chains (θ^2) z _ u.1
  have b : MarchCap (planTwo 𝓕 θ) (θ+θ+θ^2) := fun z _ u =>
    a.split _ z _ u.1
  unfold exceptions at h
  have g := h.restore (θ := θ) cap root ((code_mono (Nat.le_add_right ..)).trans e) (by omega)
  have h₁ : Test (planOne 𝓕 θ) k (2*θ^2+1+θ^2)
      (repeatFee k (repeatFee k F (2*θ+1)) (θ^2+1)) :=
    (g.chains (cap.restore θ) e (by omega)).mono (fun _ _ u => u.1)
  have h₂ : Test (planTwo 𝓕 θ) k (0+θ^2)
      (bump k (repeatFee k (repeatFee k F (2*θ+1)) (θ^2+1))) := by
    rw [zero_add]
    exact (h₁.chopped (fun _ _ u => u.2) a e).mono (fun _ _ u => u.1)
  exact h₂.trimmed (fun _ _ u => u.2) b (by omega) (by omega) (by omega)
    ((code_mono (by omega)).trans e) _

#print axioms plan_uniform
#print axioms plan_test

end Flex
end
end SCG.Hardy
