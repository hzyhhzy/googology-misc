import HardyGM.FlexBridge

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

theorem Test.clear (h : Test 𝓕 k n F) :
    Test (fun z => Marked.clear (𝓕 z)) k n F := by
  constructor
  intro j P Ω I o w A T D M₀ W₀ c₀ i₀ time L₀ z₀ h₀ v₀ a d₀ G M u c
  apply h.bridge h₀ v₀ a d₀ (fun i S L => L = M i ∧ (G i).G.roots = [] ∧ SameBase (G i) S ∧
    ∀ e, S.φ e = (G i).φ e)
  · intro s i d
    obtain ⟨W,⟨r,B,m,b,l⟩,k,q⟩ := c s i d
    rw [l] at q
    have f := b.trans k.sameBase
    refine ⟨B.base.relabel (G i).φ,M i,⟨B,m,isCompletionOf_relabel _ _,q⟩,
      ⟨fun e v => (u _ _ d).1 e (f.edgeSet_eq ▸ v),(u _ _ d).2⟩,rfl,?_,
      f.symm.trans (isCompletionOf_relabel _ _).sameBase,fun _ => rfl⟩
    rw [k.G_eq,r]
  rintro i l R T _ _ ⟨rfl,g,b,k⟩ ⟨rfl,g',b',k'⟩ ⟨t,d,v,f,z⟩
  have y : SameBase (A.roll t (G i)) (A.roll t R) :=
    aligned b (fun e _ => Or.inr (by rw [k]))
  refine ⟨t,d,v,f,realizable_transfer z y.symm b'.symm ?_ (by simp [Motion.roll,g,g']) ?_⟩
  · intro e w
    have m := z.1.φ_le e (y.edgeSet_eq ▸ w)
    rwa [Motion.φ,k,k'] at m
  intro i h
  simp [Motion.roll,g] at h

theorem Test.increase (h : Test 𝓕 k n (repeatFee k F r)) (v : r ≤ b) :
    Test 𝓕 k n (repeatFee k F b) := by
  induction v with
  | refl => exact h
  | step l ih => exact ih.bump

theorem Test.tile {B : Type} [Finite B] (f : B → ℕ → Set (Form α β))
    (u₀ : Nat.card B ≤ k) (h : ∀ b, Test (f b) k n F)
    (p : ∀ z, ∀ W ∈ 𝓕 z, ∃ b, W ∈ f b z) :
    Test 𝓕 k n (Flex.bump k F) := by
  constructor
  intro j P Ω I o w A T D M₀ W₀ c₀ i₀ time L₀ z₀ h₀ v₀ a d₀ G M u c
  let E := fun b => D.subset (fun x => Marked.Fits (f b (z₀ x)) n (G x) (M x))
  have b := Posted.cover (D := D) (G := E) v₀.seen ((Nat.le_succ _).trans (enough v₀))
    (u₀.trans h₀) (fun b => (h b).pay h₀ (earlier v₀) a (d₀.prior.restrict _) G M
      (fun _ _ r => u _ _ r.1) (fun _ _ r => r.2))
  have t := b (by
    intro s i d
    obtain ⟨W,m,y⟩ := c s i d
    obtain ⟨e,l⟩ := p _ W m
    exact ⟨e,d,W,l,y⟩)
  exact Posted.grow t (by simp only [Flex.bump];omega)
    (fun x => (Nat.add_le_add_left (by decide : 5 ≤ 100) _).trans (surplus F (d₀.pos x) _))

theorem Test.interval {f : ℕ → ℕ → Set (Form α β)} (v : r ≤ k)
    (h : ∀ b < r, Test (f b) k n F) :
    Test (fun z => ⋃ b, ⋃ _ : b < r, f b z) k n (Flex.bump k F) := by
  refine Test.tile (fun b : Fin r => f b.val) (by simpa using v) (fun b => h _ b.isLt) ?_
  intro z W u
  simp only [mem_iUnion,exists_prop] at u
  obtain ⟨b,w,l⟩ := u
  exact ⟨⟨b,w⟩,l⟩

theorem Test.union (h : Test 𝓕 k n F) (g : Test 𝓗 k n F) (v : 2 ≤ k) :
    Test (fun z => 𝓕 z ∪ 𝓗 z) k n (Flex.bump k F) := by
  refine Test.tile (fun b : Bool => if b then 𝓕 else 𝓗) (by simpa using v) ?_ ?_
  · rintro (_|_)
    · exact g
    exact h
  rintro z W (m|m)
  · exact ⟨true,m⟩
  exact ⟨false,m⟩

#print axioms Test.tile

end Flex
end
end SCG.Hardy
