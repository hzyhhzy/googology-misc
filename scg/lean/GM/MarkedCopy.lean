import GM.MarkedIsolate
import GM.OrbitTangles
import GraphMinor.GM20.Retag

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

/-- The surviving original edges keep their own names in a partial heart.
The others get names outside the original graph. A recorded turn accounts
for a different order of the three roots on a singleton. -/
structure Copy (W : Form α β) (R : Patchwork Ω α β) (f : β → β) (t : β → Spin) : Prop where
  vertices : R.G.vertexSet = W.base.G.vertexSet
  roots : R.G.roots = W.base.G.roots
  edges : f '' W.base.G.edgeSet = R.G.edgeSet
  inj : InjOn f W.base.G.edgeSet
  dom : R.dom = R.G.edgeSet
  all : W.base.dom = W.base.G.edgeSet
  ends : ∀ e ∈ W.base.G.edgeSet, R.G.ends (f e) = W.base.G.ends e
  order : ∀ e ∈ W.base.G.edgeSet, R.μ (f e) = (t e).turn (W.base.μ e)
  patch : ∀ e ∈ W.base.G.edgeSet, R.Δ (f e) = W.base.Δ e
  off : FixedOff W.marks t

variable {f : β → β}

omit [Preorder Ω] in
theorem Copy.mem (c : Copy W R f t) (m : e ∈ W.base.G.edgeSet) : f e ∈ R.G.edgeSet :=
  c.edges ▸ mem_image_of_mem _ m

theorem Copy.finish {X : PartialPatchwork Ω α β} {S : Patchwork Φ α β}
    (c : Copy W X f t) (a : IsCompletion ι X S) : Copy W S f t := by
  refine ⟨?_,?_,?_,c.inj,?_,c.all,?_,?_,?_,c.off⟩
  · rw [a.G_eq,c.vertices]
  · rw [a.G_eq,c.roots]
  · rw [a.G_eq,c.edges]
  · rw [a.G_eq,a.dom_eq,c.dom]
  · rw [a.G_eq]; exact c.ends
  · intro e h
    exact (a.μ_eq (c.dom ▸ c.mem h)).trans (c.order e h)
  exact fun e h => (a.Δ_eq (c.mem h)).trans (c.patch _ h)

theorem Copy.both [Nonempty β] (c : Copy W R f t)
    (h : T.G = W.base.G) (d : T.dom = W.base.dom)
    (a : ∀ e ∈ W.base.G.edgeSet, T.μ e = (t e).turn (W.base.μ e))
    (b : ∀ e ∈ W.base.G.edgeSet, T.Δ e = W.base.Δ e)
    (g : ∀ e ∈ W.base.G.edgeSet, T.φ e = R.φ (f e)) :
    Simulated T R ∧ Simulated R T := by
  have inv : ∀ e ∈ W.base.G.edgeSet, Function.invFunOn f W.base.G.edgeSet (f e) = e :=
    fun e m => c.inj (Function.invFunOn_mem ⟨e,m,rfl⟩) m (Function.invFunOn_eq ⟨e,m,rfl⟩)
  let k := Function.invFunOn f W.base.G.edgeSet
  have ki : InjOn k R.G.edgeSet := by
    rw [← c.edges]
    rintro _ ⟨e,m,rfl⟩ _ ⟨i,u,rfl⟩ q
    exact congrArg f ((inv _ m).symm.trans (q.trans (inv _ u)))
  have ke : k '' R.G.edgeSet = W.base.G.edgeSet := by
    rw [← c.edges,Set.image_image]
    exact (Set.image_congr (show EqOn (k ∘ f) id W.base.G.edgeSet from inv)).trans (Set.image_id _)
  constructor
  · refine ⟨_,_,isRealizableExpansion_of_rename (P := T) (P' := R) f ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_⟩
    · rw [h,c.vertices]
    · rw [h,c.roots]
    · rw [h,c.edges]
    · rw [h]; exact c.inj
    · rw [h]
      exact fun e m v => show v ∈ R.G.ends (f e) ↔ v ∈ W.base.G.ends e by rw [c.ends _ m]
    · rw [h,d,c.all,c.dom]
      exact fun _ m => iff_of_true m (c.mem m)
    · rw [d,c.all]; exact fun e m => (c.order _ m).trans (a e m).symm
    · rw [d,c.all]; exact fun e m => (c.patch _ m).trans (b e m).symm
    rw [h]; exact fun _ m => (g _ m).symm
  refine ⟨_,_,isRealizableExpansion_of_rename (P := R) (P' := T) k ?_ ?_ ?_ ki
    ?_ ?_ ?_ ?_ ?_⟩
  · rw [h,c.vertices]
  · rw [h,c.roots]
  · rw [h,ke]
  · rw [h,← c.edges]
    rintro _ ⟨e,m,rfl⟩ v
    change v ∈ W.base.G.ends (k (f e)) ↔ v ∈ R.G.ends (f e)
    rw [c.ends _ m,show k (f e) = e from inv _ m]
  · rw [d,c.all,c.dom]
    exact fun _ m => iff_of_true m (ke ▸ mem_image_of_mem _ m)
  · rw [c.dom,← c.edges]
    rintro _ ⟨e,m,rfl⟩
    rw [show k (f e) = e from inv _ m,a _ m,c.order _ m]
  · rw [c.dom,← c.edges]
    rintro _ ⟨e,m,rfl⟩
    rw [show k (f e) = e from inv _ m,b _ m,c.patch _ m]
  rw [← c.edges]
  rintro _ ⟨e,m,rfl⟩
  rw [show k (f e) = e from inv _ m,g _ m]

#print axioms Copy.both

end Marked

end Halls

end
end SCG.GMT
