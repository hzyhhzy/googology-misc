import GM.MarkedEdge
import GraphMinor.GM20.Section4h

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

/-- Adding a bounded number of edges all of whose ends are roots.
The labels of these edges need no rotation. -/
def many (𝓕 : Set (Form α β)) (k : ℕ) : Set (Form α β) :=
  {W | ∃ D ⊆ W.base.G.edgeSet, D.ncard ≤ k ∧
    (∀ f ∈ D, ∀ v, W.base.G.Inc f v → v ∈ W.base.G.roots) ∧
    ∃ B ∈ 𝓕, IsCompletionOf B.base (W.base.deleteEdges D) ∧ W.marks = B.marks}

theorem empty_delete {R : UnlabeledPatchwork α β} : IsCompletionOf R (R.deleteEdges ∅) :=
  ⟨RootedHypergraph.ext_of rfl sdiff_empty (by
    change (R.G.toHypergraph.deleteEdges ∅).Inc = R.G.toHypergraph.Inc
    rw [hyper_deleteEdges_empty]) rfl,sdiff_empty,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Rated.many (h : Rated 𝓕) (k : ℕ) : Rated (Marked.many 𝓕 k) := by
  induction k with
  | zero =>
    apply h.transfer 0
    rintro W ⟨D,u,g,_,B,m,o,b⟩
    have e := (ncard_eq_zero (W.base.G.edgeSet_finite.subset u)).mp (Nat.le_zero.mp g)
    subst D
    exact ⟨B,m,o.trans empty_delete.symm,by rw [b]; exact Leaves.refl _⟩
  | succ k ih =>
    refine (ih.unite ih.adjoin).mono ?_
    rintro W ⟨D,u,g,y,B,m,o,l⟩
    rcases D.eq_empty_or_nonempty with a|⟨f,p⟩
    · exact Or.inl ⟨D,u,by simp [a],y,B,m,o,l⟩
    right
    have b : W.marks ⊆ (W.base.deleteEdges {f}).G.edgeSet := by
      rw [l]
      intro e z
      have i : e ∈ (W.base.deleteEdges D).G.edgeSet := o.G_eq ▸ B.subset z
      exact ⟨i.1,fun t => i.2 ((show e = f from t).symm ▸ p)⟩
    refine ⟨f,u p,y _ p,⟨_,_,b⟩,?_,IsCompletionOf.refl _,rfl⟩
    refine ⟨D \ {f},fun e z => ⟨u z.1,z.2⟩,?_,fun e z v a => y _ z.1 v a.1,B,m,?_,l⟩
    · rw [ncard_sdiff_singleton_of_mem p]
      omega
    have q : {f} ∪ (D \ {f}) = D := by
      ext
      simp only [mem_union,mem_singleton_iff,mem_sdiff]
      constructor
      · rintro (rfl|m)
        · exact p
        exact m.1
      intro m
      exact or_iff_not_imp_left.mpr fun a => ⟨m,a⟩
    have e := deleteEdges_deleteEdges W.base {f} (D \ {f})
    rw [q] at e
    exact o.trans e.symm

#print axioms Rated.many

end Marked

end Halls

end
end SCG.GMT
