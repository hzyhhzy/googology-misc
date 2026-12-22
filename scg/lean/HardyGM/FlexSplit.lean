import HardyGM.FlexBag
import HardyGM.FlexTrim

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

/- A bound accompanies the output of marked condensation. It applies
   before trimming and is inherited from the original patchwork.
   Based on GM.MarkedSplit and GraphMinor GM XX §4, see ../GM/LICENSE-GraphMinor. -/
def splitAt (𝓕 : ℕ → Set (Form α β)) (K : ℕ) (z : ℕ) :=
  {W ∈ Marked.chopped (𝓕 z) K | W.base.G.edgeSet.ncard ≤ z}

theorem Test.chopped {K N : ℕ} (h : Test 𝓕 k (K+N) F)
    (hrem : ∀ z, ∀ W ∈ 𝓕 z, W.base.IsRemovable)
    (cap : MarchCap 𝓕 n) (v : codeCount n ≤ k) :
    Test (splitAt 𝓕 K) k N (Flex.bump k F) := by
  constructor
  intro j P Ω I o w A T D M₀ W₀ c₀ i₀ time L₀ z₀ h₀ v₀ a d₀ G M u c
  have : WellQuasiOrderedLE (GM20.Bag Ω n) := wqo_bag w n
  have y := bag_paid v₀.seen (enough v₀) (by have := v₀.start;omega) v a.paid
  refine h.join h₀ v₀ a d₀ y (by omega)
    (fun i => bagAt T.main T.price (time i) (L₀ i) (z₀ i) n)
    (fun _ _ d _ t => bag_charge t (d₀.pos _) (d₀.large _ _ d))
    (fun i S L => ∃ X, Packed n (G i) (M i) S L X) ?_ ?_
  · intro s i d
    obtain ⟨W,⟨⟨B,m,hV,hr,hd₁,hd₂,X,hA,hU,hdis,hfeas,L,l,good⟩,len⟩,hQ,q⟩ := c s i d
    choose! f mf ef uf df using good
    let J := {e ∈ L | f e ∈ M i}
    have z (e) (he : e ∈ L) := B.subset (l.sub he)
    have few : (L \ J).ncard ≤ N := by
      refine (Set.ncard_le_ncard_of_injOn (t := W.marks \ M i) f ?_ ?_ W.finite.sdiff).trans q.few
      · exact fun e g => ⟨mf _ g.1,fun p => g.2 ⟨g.1,p⟩⟩
      intro e x g y b
      by_contra ne
      have b₁ := hdis e (z _ x.1) g (z _ y.1) ne
      rw [ef _ x.1,ef _ y.1,b] at b₁
      exact Set.disjoint_left.mp b₁ (mem_singleton _) (mem_singleton _)
    let Q := G i
    let code : β → Pack Ω n := fun e =>
      if e ∈ J then Sum.inl (Q.φ (f e)) else Sum.inr (bag n (Q.restrict (X e)))
    let S := B.base.relabel code
    have w₀ (e) (r : e ∈ J) : S.φ e = Sum.inl (Q.φ (f e)) := ite_eq_left r
    have w₁ (e) (r : e ∉ J) : S.φ e = Sum.inr (bag n (Q.restrict (X e))) := ite_eq_right r
    have hb := hQ.sameBase
    have o : Pieces n Q S X :=
      { vertexSet_eq := hV.trans hb.vertexSet_eq.symm
        roots_eq := hr.trans (congrArg (·.roots) hQ.G_eq).symm
        dom_S := hd₁
        dom_Q := hb.dom_eq.trans (hd₂.trans hb.edgeSet_eq.symm)
        le := fun e he ↦ hb.hyper ▸ (hA e he).1
        vertexSet_A := fun e he ↦ (hA e he).2.1
        roots_A := fun e he ↦ (hA e he).2.2
        iUnion_eq := hU.trans hb.edgeSet_eq.symm
        disjoint := hdis
        feasible := fun e he K hK ↦ feasible_transfer hb (hA e he).1 (hfeas e he K hK)
        removable := fun e he ↦ hrem (z₀ i) B m e he
        roots_le := fun e he ↦ by
          rw [(hA e he).2.2]
          exact cap (z₀ i) B m e (hd₁ ▸ he) }
    refine ⟨S,J,⟨B,m,isCompletionOf_relabel _ _,l.shrink (fun _ j => j.1) few B.finite⟩,
      ⟨?_,?_⟩,X,o,?_,fun e _ => w₁ e⟩
    · intro e r
      by_cases t : e ∈ J
      · rw [w₀ _ t]
        exact (u _ _ d).1 _ (hb.edgeSet_eq ▸ W.subset (mf _ t.1))
      rw [w₁ _ t]
      refine bag_entry _ ((u _ _ d).1.restrict (o.le _ r)) ?_
      have l' : Q.G.edgeSet.ncard ≤ z₀ i := hb.edgeSet_eq.symm ▸ len
      exact (Set.ncard_le_ncard (o.le _ r).edgeSet_subset Q.G.edgeSet_finite).trans l'
    · intro e r
      rw [w₀ _ r]
      obtain ⟨p,v⟩ := (u _ _ d).2 _ r.2
      exact ⟨p,_,v,trivial,rfl⟩
    · intro e r
      have v := W.subset (mf _ r.1)
      exact ⟨f e,r.2,ef _ r.1,(hQ.μ_eq (hd₂ ▸ v)).trans (uf _ r.1),
        (hQ.Δ_eq v).trans (df _ r.1),w₀ _ r⟩
  rintro i j S T _ _ ⟨_,r⟩ ⟨_,b⟩ z
  exact r.back b z

#print axioms Test.chopped

end Flex
end
end SCG.Hardy
