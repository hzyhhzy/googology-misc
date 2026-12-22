import HardyGM.FlexCapture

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

variable {θ : ℕ}

theorem planOne_sub (h : 𝓕 n ⊆ 𝓗 m) : planOne 𝓕 θ n ⊆ planOne 𝓗 θ m := by
  rintro W ⟨⟨B,⟨D,⟨b,f,v,⟨Q,t,g⟩,a⟩,r⟩,p⟩,s⟩
  exact ⟨⟨B,⟨D,⟨b,f,v,⟨Q,h t,g⟩,a⟩,r⟩,p⟩,s⟩

theorem result_mono (h : Monotone 𝓕) : Monotone (result 𝓕 θ) := by
  rintro n m v W ⟨B,⟨⟨⟨C,a,l⟩,u⟩,s⟩,p⟩
  exact ⟨B,⟨⟨⟨C,planOne_sub (h v) a,l⟩,u.trans v⟩,s⟩,p⟩

theorem planOne_rated (h : Rated (⋃ z, 𝓕 z)) :
    Rated (⋃ z, planOne 𝓕 θ z) := by
  refine ((h.restore θ).chains (θ^2)).mono ?_
  intro W w
  obtain ⟨z,u⟩ := mem_iUnion.mp w
  obtain ⟨⟨B,⟨D,⟨b,f,v,⟨Q,t,g⟩,a⟩,r⟩,p⟩,_⟩ := u
  exact ⟨B,⟨D,⟨b,f,v,⟨Q,mem_iUnion.mpr ⟨z,t⟩,g⟩,a⟩,r⟩,p⟩

theorem planTwo_rated [Infinite β] (h : Rated (⋃ z, 𝓕 z)) :
    Rated (⋃ z, planTwo 𝓕 θ z) := by
  have rem : ∀ W ∈ ⋃ z, planOne 𝓕 θ z, W.base.IsRemovable := by
    intro W w
    exact (mem_iUnion.mp w).choose_spec.2
  refine ((planOne_rated h).chopped rem (2*θ^2+1)).mono ?_
  intro W w
  obtain ⟨z,⟨⟨⟨B,u,p⟩,_⟩,_⟩⟩ := mem_iUnion.mp w
  exact ⟨B,mem_iUnion.mpr ⟨z,u⟩,p⟩

theorem result_rated [Infinite β] (h : Rated (⋃ z, 𝓕 z)) :
    Rated (⋃ z, result 𝓕 θ z) := by
  have act : ∀ W ∈ ⋃ z, planTwo 𝓕 θ z, IsActive W.base := by
    intro W w
    exact (mem_iUnion.mp w).choose_spec.2
  refine ((planTwo_rated h).trimmed act θ (θ^2)).mono ?_
  intro W w
  obtain ⟨z,B,u,p⟩ := mem_iUnion.mp w
  exact ⟨B,mem_iUnion.mpr ⟨z,u⟩,p⟩

#print axioms result_mono
#print axioms result_rated

end Flex
end
end SCG.Hardy
