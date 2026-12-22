import GM.MarkedPorts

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

omit [Preorder Ω] in
/-- Realize a change of edge names, a choice of order and a new label
assignment on a fully ordered form. -/
theorem rebuild [Nonempty β] (W : Form α β) {f : β → β} (d : W.base.dom = W.base.G.edgeSet)
    (i : InjOn f W.base.G.edgeSet) (l : FixedOff W.marks t) (a : β → Ω) :
    ∃ R : Patchwork Ω α β, Copy W R f t ∧ ∀ e ∈ W.base.G.edgeSet, R.φ (f e) = a e := by
  let H := W.base
  let k := Function.invFunOn f H.G.edgeSet
  have r : ∀ e ∈ H.G.edgeSet, k (f e) = e := fun e m =>
    i (Function.invFunOn_mem ⟨e,m,rfl⟩) m (Function.invFunOn_eq ⟨e,m,rfl⟩)
  let B : RootedHypergraph α β :=
    { vertexSet := H.G.vertexSet
      edgeSet := f '' H.G.edgeSet
      Inc := fun e v => e ∈ f '' H.G.edgeSet ∧ H.G.Inc (k e) v
      vertex_mem_of_inc := fun _ _ y => H.G.vertex_mem_of_inc y.2
      edge_mem_of_inc := fun _ _ y => y.1
      vertexSet_finite := H.G.vertexSet_finite
      edgeSet_finite := H.G.edgeSet_finite.image _
      roots := H.G.roots
      roots_nodup := H.G.roots_nodup
      roots_subset := H.G.roots_subset }
  have y : ∀ e ∈ H.G.edgeSet, B.ends (f e) = H.G.ends e := by
    intro e m
    ext v
    change (f e ∈ f '' H.G.edgeSet ∧ H.G.Inc (k (f e)) v) ↔ _
    rw [r _ m]
    exact and_iff_right (mem_image_of_mem _ m)
  let R : Patchwork Ω α β :=
    { G := B
      dom := B.edgeSet
      μ := fun e => (t (k e)).turn (H.μ (k e))
      Δ := H.Δ ∘ k
      φ := a ∘ k
      dom_subset := subset_rfl
      μ_nodup := by
        rintro _ ⟨e,m,rfl⟩
        rw [r _ m]
        exact Spin.nodup _ (H.μ_nodup _ (d ▸ m))
      μ_set := by
        rintro _ ⟨e,m,rfl⟩
        rw [r _ m,y _ m,← H.μ_set _ (d ▸ m)]
        ext
        exact Spin.mem
      Δ_verts := by
        rintro _ ⟨e,m,rfl⟩
        rw [Function.comp_apply,r _ m,H.Δ_verts _ m,y _ m]
      Δ_free := fun _ m n => absurd m n }
  refine ⟨R,⟨rfl,rfl,rfl,i,rfl,d,y,?_,?_,l⟩,?_⟩
  · intro e m
    change (t (k (f e))).turn (H.μ (k (f e))) = _
    rw [r _ m]
  · intro e m
    exact congrArg H.Δ (r e m)
  exact fun e m => congrArg a (r e m)

#print axioms rebuild

end Marked

end Halls

end
end SCG.GMT
