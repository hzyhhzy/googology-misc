import HardyGM.FlexTest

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

theorem Test.bridge [WellQuasiOrderedLE Φ] {R : I → I → Prop}
    (u : Test 𝓕 k n F) (l : k ≤ c) (v : Ready F P M w c)
    (a : Funds T' w c M i) (d : Clocked k F w D time L z)
    (p : I → Patchwork Φ α β → Set β → Prop)
    (enter : ∀ s x, D.on s x → ∃ X J, Marked.Fits (𝓕 (z x)) n X J ∧
      T'.good s (time x) (L x) X J ∧ p x X J)
    (back : ∀ x y X W J K, p x X J → p y W K → matchOn V J X W → R x y) :
    Posted w c D (Records R time) M (i+F.steps) (fun x => F.gain (z x)*L x) := by
  let E : Family P (I × Patchwork Φ α β × Set β) := {
    on s y := D.on s y.1 ∧ Marked.Fits (𝓕 (z y.1)) n y.2.1 y.2.2 ∧
      T'.good s (time y.1) (L y.1) y.2.1 y.2.2 ∧ p y.1 y.2.1 y.2.2
    grow h t := ⟨D.grow h t.1,t.2.1,Marked.Valid.grow t.2.2.1 h,t.2.2.2⟩ }
  have e : Clocked k F w E (time ∘ Prod.fst) (L ∘ Prod.fst) (z ∘ Prod.fst) :=
    ⟨d.size.pre _,fun _ => d.pos _,fun _ _ b => d.start _ _ b.1,fun _ _ b => d.large _ _ b.1⟩
  have b := u.pay l v a e (fun y => y.2.1) (fun y => y.2.2)
    (fun _ _ t => t.2.2.1) (fun _ _ t => t.2.1)
  refine b.represent (fun x y => y.1 = x ∧ p x y.2.1 y.2.2) ?_ ?_
  · intro s x t
    obtain ⟨X,J,y,q,r⟩ := enter s x t
    exact ⟨(x,X,J),⟨t,y,q,r⟩,⟨rfl,r⟩,le_rfl⟩
  rintro _ _ ⟨x,U,J⟩ ⟨y,B,K⟩ ⟨rfl,h⟩ ⟨rfl,t⟩ r
  exact Or.imp (back _ _ _ _ _ _ h t) id r

theorem Test.change [WellQuasiOrderedLE Φ] {R : I → I → Prop} {e : ℕ}
    (u : Test 𝓕 k n F) (l : k ≤ c) (v : Ready (Flex.bump k F) P M w c)
    (d : Clocked k (Flex.bump k F) w D time L z)
    (a : Funds T' w c M (i+e)) (t : e ≤ k+12)
    (p : I → Patchwork Φ α β → Set β → Prop)
    (enter : ∀ s x, D.on s x → ∃ X J, Marked.Fits (𝓕 (z x)) n X J ∧
      T'.good s (time x) (weight (z x)*L x) X J ∧ p x X J)
    (back : ∀ x y X W J K, p x X J → p y W K → matchOn V J X W → R x y) :
    Posted w c D (Records R time) M (i+(Flex.bump k F).steps)
      (fun x => (Flex.bump k F).gain (z x)*L x) := by
  have e : Clocked k F w D time (fun x => weight (z x)*L x) z :=
    ⟨d.size,fun x => Nat.mul_pos (weight.pos _) (d.pos _),d.start,d.large⟩
  have r := u.bridge l (earlier v) a e p enter back
  refine Posted.grow r (by simp only [Flex.bump];omega) ?_
  exact fun x => (Nat.mul_assoc ..).ge

theorem Test.transfer (pay : Test 𝓕 k n F)
    (h : ∀ z, ∀ W ∈ 𝓗 z, ∃ B ∈ 𝓕 z, GM20.IsCompletionOf B.base W.base ∧ B.marks = W.marks) :
    Test 𝓗 k n F := by
  constructor
  intro j P Ω I o w A T D M₀ W₀ c₀ i₀ time L₀ z₀ h₀ v₀ a d₀ G M u c
  apply pay.pay h₀ v₀ a d₀ G M u
  intro s i e
  obtain ⟨W,m,o,r⟩ := c _ _ e
  obtain ⟨B,g,k,l⟩ := h _ W m
  exact ⟨B,g,k.trans o,by rw [l]; exact r⟩

#print axioms Test.change

end Flex
end
end SCG.Hardy
