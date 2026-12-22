import GM.MarkedPack

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

-- Adapted from GraphMinor/GM20/Defs.lean (IsCondensation).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
def Chopped (B W : Form α β) (K : ℕ) : Prop :=
  B.base.G.vertexSet = W.base.G.vertexSet ∧ B.base.G.roots = W.base.G.roots ∧ B.base.dom = B.base.G.edgeSet ∧
    W.base.dom = W.base.G.edgeSet ∧ ∃ A : β → RootedHypergraph α β,
      (∀ e ∈ B.base.G.edgeSet, (A e).toHypergraph ≤ W.base.G.toHypergraph ∧
        (A e).vertexSet = B.base.G.ends e ∧ (A e).roots = B.base.μ e) ∧
      (⋃ e ∈ B.base.G.edgeSet, (A e).edgeSet) = W.base.G.edgeSet ∧
      (∀ e ∈ B.base.G.edgeSet, ∀ e' ∈ B.base.G.edgeSet, e ≠ e' → Disjoint (A e).edgeSet (A e').edgeSet) ∧
      (∀ e ∈ B.base.G.edgeSet, ∀ K ∈ B.base.Δ e, IsFeasibleGrouping (W.base.restrict (A e)) K) ∧
      ∃ L, Leaves B.marks L K ∧
        ∀ e ∈ L, ∃ f ∈ W.marks, (A e).edgeSet = {f} ∧ W.base.μ f = B.base.μ e ∧
          W.base.Δ f = B.base.Δ e

def chopped (𝓕 : Set (Form α β)) (K : ℕ) := {W | ∃ B ∈ 𝓕, Chopped B W K}

-- Adapted from GraphMinor/GM20/Section4e.lean (theorem_4_10_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem Rated.chopped [Infinite β] (h : Rated 𝓕)
    (hrem : ∀ W ∈ 𝓕, W.base.IsRemovable) (K : ℕ) :
    Rated (Marked.chopped 𝓕 K) := by
  obtain ⟨n,hN⟩ := theorem_4_1_proof h.static
  refine ⟨theorem_4_10_proof h.static ?_ ?_,?_⟩
  · rintro _ ⟨B,m,rfl⟩
    exact hrem _ m
  · rintro _ ⟨W,⟨B,m,hV,hr,d₁,d₂,X,c,a,y,r,_⟩,rfl⟩
    exact ⟨_,mem_image_of_mem _ m,hV,hr,d₁,d₂,X,c,a,y,r⟩
  intro j P Ω I _ w A Y U D N a G M u c
  have : WellQuasiOrderedLE (GM20.Bag Ω n) := wqo_bag w n
  have : WellQuasiOrderedLE (Pack Ω n) := wqo_disjointUnion w this
  apply h.bridge (K+N) (a.join (bags a.paid n))
    (fun i S L => ∃ X, Packed n (G i) (M i) S L X)
  · intro s i d
    obtain ⟨W,⟨B,m,hV,hr,hd₁,hd₂,X,hA,hU,hdis,hfeas,L,l,good⟩,hQ,q⟩ := c s i d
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
        removable := fun e he ↦ hrem B m e he
        roots_le := fun e he ↦ by
          rw [(hA e he).2.2]
          exact hN _ (mem_image_of_mem _ m) e (hd₁ ▸ he) }
    refine ⟨S,J,⟨B,m,isCompletionOf_relabel _ _,l.shrink (fun _ j => j.1) few B.finite⟩,
      ⟨?_,?_⟩,X,o,?_,fun e _ => w₁ e⟩
    · intro e r
      by_cases t : e ∈ J
      · rw [w₀ _ t]
        exact (u _ _ d).1 _ (hb.edgeSet_eq ▸ W.subset (mf _ t.1))
      rw [w₁ _ t]
      exact bag_on _ ((u _ _ d).1.restrict (o.le _ r))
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

#print axioms Rated.chopped

end Marked

end Halls

end
end SCG.GMT
