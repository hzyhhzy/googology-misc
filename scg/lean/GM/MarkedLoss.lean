import GM.MarkedOne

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

variable {ℒ : Set (RootedHypergraph α β)} {ℳ : Set (Hypergraph α β × Hypergraph α β)}
    {P₀ : UnlabeledPatchwork α β} {Hot : Set β}

variable {G₀ C₀ D₀ : RootedHypergraph α β} {ι : Type} {X : ι → Hypergraph α β}
    {Z₀ : Set α} {part : RootedHypergraph α β → Set (RootedHypergraph α β)}

theorem Single.member (u : Single G₀ Hot C₀) (h : IsRootedLocation G₀ ℒ)
    (m : C₀ ∈ ℒ) (b : SplitFamily G₀ ℒ X) : C₀ ∈ splitSet ℒ X := by
  have c := (h.isComplemented m).le
  obtain ⟨e,_,k,_⟩ := u.one
  have q : e ∈ C₀.edgeSet := k ▸ mem_singleton _
  obtain ⟨j,g⟩ := b.cover_e _ (c.edgeSet_subset q)
  exact ⟨C₀,m,j,(u.whole c (b.le j) q g).symm⟩

theorem Single.owned (u : Single G₀ Hot C₀) (h : IsRootedLocation G₀ ℒ)
    (m : C₀ ∈ ℒ) (b : SplitFamily G₀ ℒ X)
    {own : RootedHypergraph α β → RootedHypergraph α β}
    (o : ∀ L, L ∈ splitSet ℒ X → own L ∈ ℒ ∧ ∃ i, L = piece (own L) (X i)) :
    own C₀ = C₀ := by
  obtain ⟨l,i,r⟩ := o C₀ (u.member h m b)
  obtain ⟨e,_,k,_⟩ := u.one
  have q : e ∈ C₀.edgeSet := k ▸ mem_singleton _
  have y : e ∈ (piece (own C₀) (X i)).edgeSet := (congrArg (·.edgeSet) r) ▸ q
  by_contra n
  exact ((h.le_complement m l (Ne.symm n)).edgeSet_subset q).2 y.1

/-- A nontrivial extra piece uses a vertex of the separator. In addition
there is at most one owner of the empty rooted hypergraph. -/
theorem lost [Infinite β] (p : Sparse G₀ Hot) (hf : ℒ.Finite) (h : IsRootedLocation G₀ ℒ)
    (b : SplitFamily G₀ ℒ X) (z : Junction X Z₀) (w : Z₀.Finite)
    {own : RootedHypergraph α β → RootedHypergraph α β}
    (o : ∀ L, L ∈ splitSet ℒ X → own L ∈ ℒ ∧ ∃ i, L = piece (own L) (X i)) :
    ∃ E ⊆ ℒ, E.ncard ≤ 2 * Z₀.ncard + 1 ∧ ∀ C ∈ ℒ, Single G₀ Hot C → C ∉ E →
      {L ∈ splitSet ℒ X | own L = C} = {C} := by
  let F := touched G₀ Hot Z₀
  have ft : F.Finite := G₀.edgeSet_finite.subset (by
    rintro e ⟨_,v,_,t⟩
    exact G₀.edge_mem_of_inc t)
  let D := {C ∈ ℒ | ∃ e ∈ F, e ∈ C.edgeSet}
  let U := {C ∈ ℒ | ∃ L : RootedHypergraph α β, own L = C ∧ L.vertexSet = ∅ ∧ L.edgeSet = ∅}
  have d : D.ncard ≤ 2 * Z₀.ncard := by
    have f : ∀ C ∈ D, ∃ e ∈ F, e ∈ C.edgeSet := fun _ r => r.2
    choose! g a u using f
    refine (Set.ncard_le_ncard_of_injOn g (fun _ c => a _ c) ?_ ft).trans (p _ w)
    intro C r B s l
    by_contra n
    exact ((h.le_complement r.1 s.1 n).edgeSet_subset (u _ r)).2 (l ▸ u _ s)
  have t : U.ncard ≤ 1 := by
    refine (ncard_le_one (hf.subset (show U ⊆ ℒ from fun _ r => r.1))).mpr ?_
    rintro _ ⟨_,L,rfl,a⟩ _ ⟨_,T,rfl,c⟩
    exact congrArg own (null_eq a c)
  refine ⟨D ∪ U,union_subset (fun _ r => r.1) (fun _ r => r.1),
    (Set.ncard_union_le _ _).trans (Nat.add_le_add d t),?_⟩
  intro C m c n
  apply subset_antisymm
  · rintro L ⟨l,r⟩
    obtain ⟨_,i,q⟩ := o _ l
    rw [r] at q
    subst L
    by_contra a
    exact n (Or.inr ⟨m,_,r,c.unique h m b z (fun e x y => n (Or.inl ⟨m,e,y,x⟩)) i a⟩)
  exact singleton_subset_iff.mpr ⟨c.member h m b,c.owned h m b o⟩

#print axioms lost

end Marked

end Halls

end
end SCG.GMT
