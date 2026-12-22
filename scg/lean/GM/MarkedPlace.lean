import GM.MarkedKeep
import GM.BlankHearts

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

variable {u : RootedHypergraph α β → β} {f : β → β} {C₀ D₀ : RootedHypergraph α β}

omit [Preorder Ω] in
theorem Plan.place [Nonempty β] (d : Plan H Hot ℒ W u f t) (m : W ∈ 𝓕)
    (v : ∀ e ∈ Hot, U.on s (H.φ e)) :
    ∃ X, IsPlaceHeart (toPartialPatchwork H) (kept ℒ W u) (f ∘ u) X ∧
      (tracked U 𝓕).on s X := by
  let a : β → WithBot Ω := fun g => if g ∈ W.marks then ↑(H.φ (f g)) else ⊥
  obtain ⟨X,c,k⟩ := rebuild W d.toRecord.dom d.inj d.off a
  have lab : ∀ g ∈ W.marks, X.φ (f g) = ↑(H.φ (f g)) :=
    fun g h => (k g (W.subset h)).trans (ite_eq_left h)
  refine ⟨X,?_,W,m,f,t,c,?_⟩
  · have sub : (rootedLocationCore H.G (kept ℒ W u)).edgeSet ⊆ H.dom := by
      rw [d.ordered]
      exact fun _ h => (mem_core_edgeSet.mp h).1
    have same : SameBase (H.relabel fun _ => ()) (toPartialPatchwork H) :=
      ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    refine
      { isRootedLocation := d.location
        injOn_newEdge := fun _ h _ j x => d.heart.injOn_newEdge h.1 j.1
          (d.inj (d.mem h.1) (d.mem j.1) x)
        newEdge_notMem_core := fun C h y => d.fresh _ h.2 (mem_core_edgeSet.mp y).1
        vertexSet_eq := c.vertices.trans d.vertices
        edgeSet_eq := c.edges.symm.trans d.edges
        roots_eq := c.roots.trans d.heart.roots_eq
        ends_core := ?_
        ends_newEdge := fun C h => (c.ends _ (d.mem h.1)).trans (d.heart.ends_newEdge h.1)
        dom_eq := ?_
        μ_core := ?_
        μ_newEdge := ?_
        Δ_core := ?_
        Δ_newEdge := fun C h => (c.patch _ (d.mem h.1)).trans ((d.heart.Δ_newEdge h.1).trans
          (feasibleGroupings_congr same (d.toRecord.loc.isComplemented h.1).le))
        φ_core := ?_
        φ_newEdge := fun C h => (k _ (d.mem h.1)).trans (ite_eq_right h.2) }
    · intro e he
      change e ∈ (rootedLocationCore H.G (kept ℒ W u)).edgeSet at he
      rw [d.core] at he
      obtain ⟨g,h,rfl⟩ := he
      obtain ⟨C,j,rfl,y⟩ := d.tagged h
      exact (c.ends _ (d.mem j)).trans ((d.heart.ends_newEdge j).trans y.ends)
    · rw [c.dom,← c.edges,d.edges]
      exact congrArg (· ∪ (f ∘ u) '' kept ℒ W u) (inter_eq_left.mpr sub).symm
    · intro e he
      have r : e ∈ (rootedLocationCore H.G (kept ℒ W u)).edgeSet := he.1
      rw [d.core] at r
      obtain ⟨g,h,rfl⟩ := r
      exact (c.order _ (W.subset h)).trans (d.order _ h).symm
    · intro C h
      rw [Function.comp_apply,c.order _ (d.mem h.1),d.off _ h.2,Spin.one]
      exact d.heart.μ_newEdge h.1
    · intro e he
      change e ∈ (rootedLocationCore H.G (kept ℒ W u)).edgeSet at he
      rw [d.core] at he
      obtain ⟨g,h,rfl⟩ := he
      exact (c.patch _ (W.subset h)).trans (d.patch _ h).symm
    · intro e he
      change e ∈ (rootedLocationCore H.G (kept ℒ W u)).edgeSet at he
      rw [d.core] at he
      obtain ⟨g,h,rfl⟩ := he
      exact lab _ h
  intro g h
  obtain ⟨C,j,rfl,y⟩ := d.tagged h
  exact ⟨_,v _ y.hot,lab _ h⟩

omit [Preorder Ω] in
theorem Capture.isolated [Infinite β] (g : Capture 𝓕 θ (H.relabel fun _ => ()) Hot)
    (u : ∀ e ∈ Hot, U.on s (H.φ e)) (d : H.dom = H.G.edgeSet) (b : IsFree H) :
    GMT.isolated (tracked U 𝓕) θ s H := by
  obtain ⟨Λ,o,lam,w,c⟩ := g
  refine ⟨Λ,o,lam,w,?_⟩
  intro j 𝒯 l y
  obtain ⟨ℒ,q,_,h,W,m,e,a,z⟩ := c j 𝒯 l y
  have r : Record H Hot ℒ W e := ⟨q,d,b,a,z⟩
  obtain ⟨f,t,p⟩ := r.plan
  obtain ⟨X,k,u⟩ := p.place m u
  exact ⟨_,X,⟨fun _ _ => WithBot.coe_ne_bot,p.location⟩,⟨_,k⟩,u,retain h⟩

#print axioms Capture.isolated

end Marked

end Halls

end
end SCG.GMT
