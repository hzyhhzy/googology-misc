import GM.MarkedRaise
import GraphMinor.GM20.Section7b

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

variable {G₀ C₀ D₀ : RootedHypergraph α β} {Z₀ : Set α}
  {l : List α} {hl : l.Nodup}

/-- A marked one-edge piece is already a subhypergraph of the full graph.
The other pieces need all the deleted vertices added as roots. -/
def tidy (G : RootedHypergraph α β) (Hot : Set β) (hl : l.Nodup)
    (C : RootedHypergraph α β) :=
  if Single G Hot C then C else liftRooted G hl C

theorem Single.sub (u : Single G₀ Hot C₀)
    (a : C₀.toHypergraph ≤ quotientVertices G₀.toHypergraph Z₀) :
    C₀.toHypergraph ≤ G₀.toHypergraph := by
  refine ⟨fun _ m => (a.vertexSet_subset m).1,a.edgeSet_subset,?_⟩
  intro e he
  obtain ⟨f,_,r,d⟩ := u.one
  rw [r] at he
  obtain rfl := mem_singleton_iff.mp he
  have m : e ∈ C₀.edgeSet := r ▸ mem_singleton _
  rw [← a.ends_eq e m]
  ext v
  exact ⟨fun h => ⟨h,(a.vertexSet_subset (C₀.roots_subset _ (show v ∈ C₀.rootSet from d.symm ▸ h))).2⟩,fun h => h.1⟩

theorem tidy_edges (G : RootedHypergraph α β) (Hot : Set β) (hl : l.Nodup)
    (C : RootedHypergraph α β) : (tidy G Hot hl C).edgeSet = C.edgeSet := by
  unfold tidy
  split <;> rfl

theorem tidy_loc (Hot : Set β)
    (m : IsComplemented (G₀.slash Z₀) C₀)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) (w : Z₀ ⊆ G₀.vertexSet) :
    IsComplemented G₀ (tidy G₀ Hot hl C₀) := by
  unfold tidy
  split
  · rename_i u
    exact ⟨u.sub m.le,fun _ h _ => u.all ▸ h,fun _ _ h _ _ => u.all ▸ h⟩
  exact isComplemented_liftRooted m z w

theorem tidy_le (Hot : Set β) (m : IsComplemented (G₀.slash Z₀) C₀)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) (w : Z₀ ⊆ G₀.vertexSet) :
    (tidy G₀ Hot hl C₀).toHypergraph ≤ (liftRooted G₀ hl C₀).toHypergraph := by
  refine (le_iff_of_le (tidy_loc _ m z w).le (liftRooted_le m.le z w)).mpr ?_
  unfold tidy
  split
  · exact ⟨subset_union_left,subset_rfl⟩
  exact ⟨subset_rfl,subset_rfl⟩

theorem tidy_roots (Hot : Set β)
    (a : C₀.toHypergraph ≤ quotientVertices G₀.toHypergraph Z₀)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) :
    (tidy G₀ Hot hl C₀).rootSet ⊆ (liftRooted G₀ hl C₀).rootSet := by
  unfold tidy
  split
  · exact fun _ m => (mem_liftRooted_rootSet' a z).mpr (Or.inl m)
  exact subset_rfl

theorem tidy_slash (Hot : Set β)
    (a : C₀.toHypergraph ≤ quotientVertices G₀.toHypergraph Z₀)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) : (tidy G₀ Hot hl C₀).slash Z₀ = C₀ := by
  unfold tidy
  split
  · refine GM20.RootedHypergraph.ext_of ?_ rfl ?_ (marchSlash_of_disjoint fun v m =>
      (a.vertexSet_subset (C₀.roots_subset v m)).2)
    · ext v
      exact ⟨fun h => h.1,fun h => ⟨h,(a.vertexSet_subset h).2⟩⟩
    funext e v
    exact propext ⟨fun h => h.1,fun h =>
      ⟨h,(a.vertexSet_subset (C₀.vertex_mem_of_inc h)).2⟩⟩
  exact slash_liftRooted a z

theorem tidy_complement (Hot : Set β) (m : IsComplemented (G₀.slash Z₀) C₀)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) (w : Z₀ ⊆ G₀.vertexSet) :
    complementHypergraph G₀ (liftRooted G₀ hl C₀) ≤
      complementHypergraph G₀ (tidy G₀ Hot hl C₀) := by
  have b := tidy_loc (hl := hl) Hot m z w
  refine (le_iff_of_le (complementHypergraph_le (isComplemented_liftRooted m z w))
    (complementHypergraph_le b)).mpr ?_
  unfold tidy
  split
  · rename_i d
    refine ⟨?_,subset_rfl⟩
    intro v h
    by_cases t : v ∈ C₀.vertexSet
    · exact Or.inr ⟨(d.sub m.le).vertexSet_subset t,d.all ▸ t⟩
    exact Or.inl ⟨(complementHypergraph_le (isComplemented_liftRooted m z w)).vertexSet_subset h,t⟩
  exact ⟨subset_rfl,subset_rfl⟩

#print axioms tidy_le
#print axioms tidy_complement

end Marked

end Halls

end
end SCG.GMT
