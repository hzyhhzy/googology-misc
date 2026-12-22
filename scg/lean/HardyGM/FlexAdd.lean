import HardyGM.FlexJoin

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

theorem Test.add (h : Test 𝓕 k (n+1) F) (r : ℕ) :
    Test (fun z => Marked.add (𝓕 z) r) k n (Flex.bump k F) := by
  constructor
  intro j P Ω I o w A T D M₀ W₀ c₀ i₀ time L₀ z₀ h₀ v₀ a d₀ G M u c
  refine h.join (e := 0) h₀ v₀ a d₀ a.paid (by omega)
    (fun x => T.full (time x) (L₀ x))
    (fun s i _ y e => ⟨e.1,(Nat.add_le_add e.2 (by decide : 5 ≤ 100)).trans
      (weight_pad (d₀.pos i) _)⟩)
    (fun i S L => ∃ f, Tail r (G i) S f ∧ L = M i \ {f}) ?_ ?_
  · intro s i d
    obtain ⟨W,⟨B,m,g,l,v,f,b,hf,k⟩,p,q⟩ := c s i d
    rw [l] at q
    let Q := G i
    let C := B.base.relabel (fun e => if e = f then Sum.inr (Q.φ e) else Sum.inl (Q.φ e))
    have y := g.trans p.sameBase
    refine ⟨C,_,⟨B,m,isCompletionOf_relabel _ _,q.drop f⟩,⟨?_,?_⟩,f,⟨v,?_,
      y.symm.trans (isCompletionOf_relabel _ _).sameBase,hf,k,fun _ => rfl⟩,rfl⟩
    · intro e z
      have t := (u s i d).1 e (y.edgeSet_eq ▸ z)
      by_cases w : e = f
      · unfold C
        change ((T.full (time i) (L₀ i)).sum (T.full (time i) (L₀ i))).on s (if e = f then _ else _)
        rw [ite_eq_left w]
        exact t
      change ((T.full (time i) (L₀ i)).sum (T.full (time i) (L₀ i))).on s (if e = f then Sum.inr (Q.φ e) else Sum.inl (Q.φ e))
      rw [ite_eq_right w]
      exact t
    · rintro e ⟨z,n⟩
      obtain ⟨p,h⟩ := (u s i d).2 _ z
      have t : C.φ e = Sum.inl (Q.φ e) := ite_eq_right (show e ≠ f from n)
      rw [t]
      exact ⟨p,_,h,trivial,rfl⟩
    rw [p.G_eq,b]
    rfl
  rintro i k X Z _ _ ⟨f,g,rfl⟩ ⟨f',g',rfl⟩ ⟨t,p,z⟩
  exact ⟨t,p.mono sdiff_subset,Tail.back ⟨f,g.turn A (p f (fun x => x.2 rfl))⟩ ⟨f',g'⟩ z⟩

#print axioms Test.add

end Flex
end
end SCG.Hardy
