import HardyGM.FlexStar
import HardyGM.FlexRestore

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

def trimFee (k r n : ℕ) (F : Fare) :=
  repeatFee k (bump k (repeatFee k F (2*n+1))) (2*r)

theorem trim_uniform {K R N : ℕ → ℕ} {G : ℕ → Fare}
    (k : Tame K) (r : Tame R) (n : Tame N) (g : Costs.Uniform G) :
    Costs.Uniform (fun p => trimFee (K p) (R p) (N p) (G p)) :=
  repeat_uniform k ((Tame.const 2).mul r) (bump_uniform k
    (repeat_uniform k (((Tame.const 2).mul n).add (Tame.const 1)) g))

theorem Test.trimmed (h : Test 𝓕 k (b+n) F) (a : ∀ z, ∀ W ∈ 𝓕 z, IsActive W.base)
    (cap : MarchCap 𝓕 m) (w : m ≤ k) (t : n+1 ≤ k) (s : 2 ≤ k)
    (p : codeCount n ≤ k) (r : ℕ) :
    Test (fun z => Marked.trimmed (𝓕 z) r n) k b (trimFee k r n F) := by
  have g := h.roots a cap w t
  have u : ∀ z, ∀ W ∈ changeRoots (𝓕 z) n, IsActive W.base := by
    rintro z W ⟨_,B,m,v,_⟩
    exact same_active v (a _ _ m)
  have root : RootCap (fun z => Marked.star (changeRoots (𝓕 z) n)) n := by
    rintro z W ⟨B,h,_,l,_⟩
    rw [l]
    exact h.1
  refine (((g.star u).many root p s r).clear).mono ?_
  rintro z W ⟨B,m,D,Z,b,j,v⟩
  have f := W.base.G.vertexSet_finite.subset b.vertices
  let l := f.toFinset.toList
  have dl : l.Nodup := Finset.nodup_toList _
  have e : ∀ x, x ∈ l ↔ x ∈ Z := fun _ => by simp [l]
  have x : ∀ y ∈ l, y ∈ W.base.G.vertexSet := fun _ h => b.vertices ((e _).mp h)
  have y : ∀ z ∈ l, z ∈ B.base.G.vertexSet := fun _ h => b.inner.vertexSet_subset (x _ h)
  let P : Form α β := ⟨B.base.reroot l dl y,B.marks,B.subset⟩
  let Q : Form α β := ⟨W.base.reroot l dl x,W.marks,W.subset⟩
  have t : W.marks ⊆ (Q.base.deleteEdges D).G.edgeSet := by
    rw [b.marks]
    exact inter_subset_right
  let S : Form α β := ⟨Q.base.deleteEdges D,W.marks,t⟩
  have p : P ∈ changeRoots (𝓕 z) n := by
    refine ⟨?_,B,m,⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,rfl⟩
    change l.length ≤ n
    simpa [l,Set.ncard_eq_toFinset_card _ f] using v
  have q : SameBase Q.base W.base := ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have s : S ∈ Marked.star (changeRoots (𝓕 z) n) := by
    refine ⟨P,p,⟨b.inner,fun _ _ h => h,?_⟩,rfl,
      ⟨rfl,b.old.dom_eq,b.old.μ_eq,b.old.Δ_eq⟩,b.marks,(same_rem q.symm b.safe).deleteEdges _⟩
    intro v e' r c i
    exact (e _).mpr (b.cut e' c.1 c.2 v r i)
  exact ⟨b.nil,Q,⟨D,b.fresh,j,fun f hf w a => (e _).mpr (b.ends f hf w a),
    S,s,IsCompletionOf.refl _,rfl⟩,q,rfl⟩
#print axioms Test.trimmed

end Flex
end
end SCG.Hardy
