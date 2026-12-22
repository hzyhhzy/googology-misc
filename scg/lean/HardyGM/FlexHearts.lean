import HardyGM.FlexSplit
import HardyGM.Masks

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

/-- A single bound for all rooted locations chosen during separation.
There can be many parts with empty edge set. Counting only the nonempty
parts would lose precisely the bound needed for padding. -/
def Within (G : RootedHypergraph α β) (z : ℕ) :=
  ∃ n, G.vertexSet.ncard ≤ n ∧ G.edgeSet.ncard ≤ n ∧ n + TreesOf.space n ≤ z

theorem Within.slash {G : RootedHypergraph α β} {z : ℕ}
    (h : Within G z) (W : Set α) : Within (G.slash W) z := by
  obtain ⟨n,g,b,c⟩ := h
  exact ⟨n,(ncard_le_ncard sdiff_subset G.vertexSet_finite).trans g,b,c⟩

theorem heart_size {P Q : UnlabeledPatchwork α β} {L : Set (RootedHypergraph α β)}
    {e : RootedHypergraph α β → β} {z : ℕ} (a : Within P.G z)
    (p : IsPatchworkHeart P L e Q) :
    Q.G.vertexSet.ncard ≤ z ∧ Q.G.edgeSet.ncard ≤ z := by
  obtain ⟨n,u,v,h⟩ := a
  have l : L ⊆ Pieces.all P.G := fun _ m => (p.isRootedLocation.isComplemented m).le
  have fin := Pieces.finite P.G
  have b := (ncard_le_ncard l fin).trans ((Pieces.count _).trans (size_bound u v))
  have t := rootedLocationCore_le p.isRootedLocation
  rw [p.vertexSet_eq,p.edgeSet_eq]
  refine ⟨(ncard_le_ncard t.vertexSet_subset P.G.vertexSet_finite).trans
      (u.trans ((Nat.le_add_right ..).trans h)),?_⟩
  exact (ncard_union_le ..).trans ((Nat.add_le_add
    ((ncard_le_ncard t.edgeSet_subset P.G.edgeSet_finite).trans v)
    ((ncard_image_le (fin.subset l)).trans b)).trans h)

theorem MarchCap.split (u : MarchCap 𝓕 m) (r : ℕ) : MarchCap (splitAt 𝓕 r) m := by
  rintro z W ⟨⟨B,y,_,_,hd,hd',A,h,b,_⟩,_⟩ f g
  have v : f ∈ W.base.G.edgeSet := hd' ▸ g
  rw [← b] at v
  simp only [mem_iUnion,exists_prop] at v
  obtain ⟨e,p,q⟩ := v
  have k : e ∈ B.base.dom := hd.symm ▸ p
  refine le_trans (b := (B.base.μ e).length) ?_ (u z B y e k)
  refine length_le_of_subset (W.base.μ_nodup f g) ?_
  intro x l
  have a : x ∈ {x | x ∈ W.base.μ f} := l
  rw [W.base.μ_set f g] at a
  have c : (A e).Inc f x := (GM10.inc_iff_of_le (h e p).1 q).mpr a
  have d := (A e).vertex_mem_of_inc c
  rw [(h e p).2.1,← B.base.μ_set e k] at d
  exact d

#print axioms heart_size
#print axioms MarchCap.split

end Flex
end
end SCG.Hardy
