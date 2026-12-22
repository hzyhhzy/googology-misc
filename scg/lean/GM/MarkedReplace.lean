import GM.MarkedMany
import GM.MarkedRestore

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

/-- A number of supplemented edges can be restored in one step.
The switch to a common root list is made once, even if edge names are reused. -/
structure Trim (W B : Form α β) (D : Set β) (Z : Set α) : Prop where
  nil : W.base.G.roots = []
  safe : W.base.IsRemovable
  fresh : D ⊆ W.base.G.edgeSet
  vertices : Z ⊆ W.base.G.vertexSet
  inner : (W.base.G.deleteEdges D).toHypergraph ≤ B.base.G.toHypergraph
  cut : ∀ e ∈ B.base.G.edgeSet, e ∉ W.base.G.edgeSet \ D → ∀ v ∈ W.base.G.vertexSet,
    B.base.G.Inc e v → v ∈ Z
  ends : ∀ e ∈ D, ∀ v, W.base.G.Inc e v → v ∈ Z
  old : IsCompletionOf (B.base.restrict (W.base.G.deleteEdges D)) (W.base.deleteEdges D)
  marks : W.marks = B.marks ∩ (W.base.G.edgeSet \ D)

def trimmed (𝓕 : Set (Form α β)) (k n : ℕ) : Set (Form α β) :=
  {W | ∃ B ∈ 𝓕, ∃ D Z, Trim W B D Z ∧ D.ncard ≤ k ∧ Z.ncard ≤ n}

theorem Rated.trimmed (h : Rated 𝓕) (a : ∀ W ∈ 𝓕, IsActive W.base) (k n : ℕ) :
    Rated (Marked.trimmed 𝓕 k n) := by
  have g := h.roots a n
  have u : ∀ W ∈ changeRoots 𝓕 n, IsActive W.base := by
    rintro W ⟨_,B,m,v,_⟩
    exact same_active v (a _ m)
  refine (((g.star u).many k).clear).mono ?_
  rintro W ⟨B,m,D,Z,b,j,v⟩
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
  have p : P ∈ changeRoots 𝓕 n := by
    refine ⟨?_,B,m,⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,rfl⟩
    change l.length ≤ n
    simpa [l,Set.ncard_eq_toFinset_card _ f] using v
  have q : SameBase Q.base W.base := ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have s : S ∈ Marked.star (changeRoots 𝓕 n) := by
    refine ⟨P,p,⟨b.inner,fun _ _ h => h,?_⟩,rfl,
      ⟨rfl,b.old.dom_eq,b.old.μ_eq,b.old.Δ_eq⟩,b.marks,(same_rem q.symm b.safe).deleteEdges _⟩
    intro v e' r c i
    exact (e _).mpr (b.cut e' c.1 c.2 v r i)
  exact ⟨b.nil,Q,⟨D,b.fresh,j,fun f hf w a => (e _).mpr (b.ends f hf w a),
    S,s,IsCompletionOf.refl _,rfl⟩,q,rfl⟩

#print axioms Rated.trimmed

end Marked

end Halls

end
end SCG.GMT
