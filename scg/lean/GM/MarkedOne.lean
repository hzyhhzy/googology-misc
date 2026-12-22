import GM.MarkedSide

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

def touched (G : RootedHypergraph α β) (Hot : Set β) (Z : Set α) :=
  {e ∈ Hot | ∃ v ∈ Z, G.Inc e v}

def Sparse (G : RootedHypergraph α β) (Hot : Set β) :=
  ∀ Z : Set α, Z.Finite → (touched G Hot Z).ncard ≤ 2*Z.ncard

def Junction (X : ι → Hypergraph α β) (Z : Set α) :=
  ∀ i j, i ≠ j → ∀ v ∈ (X i).vertexSet, v ∈ (X j).vertexSet → v ∈ Z

theorem Single.whole {D : Hypergraph α β} (u : Single G₀ Hot C₀)
    (h : C₀.toHypergraph ≤ G₀.toHypergraph) (b : D ≤ G₀.toHypergraph)
    (q : e ∈ C₀.edgeSet) (g : e ∈ D.edgeSet) : piece C₀ D = C₀ := by
  obtain ⟨f,_,m,l⟩ := u.one
  rw [m] at q
  obtain rfl := mem_singleton_iff.mp q
  have t : C₀.vertexSet ⊆ D.vertexSet := by
    rw [u.all,l,b.ends_eq _ g]
    exact fun _ v => D.vertex_mem_of_inc v
  have s : C₀.edgeSet ⊆ D.edgeSet := by rw [m]; exact singleton_subset_iff.mpr g
  have a := piece_le (G := G₀) h b
  have eq := eq_of_le_of_vertexSet_eq_of_edgeSet_eq a (le_refl _)
    (show (piece C₀ D).vertexSet = C₀.vertexSet from inter_eq_left.mpr t)
    (show (piece C₀ D).edgeSet = C₀.edgeSet from inter_eq_left.mpr s)
  exact GM20.RootedHypergraph.ext_of (congrArg Hypergraph.vertexSet eq)
    (congrArg Hypergraph.edgeSet eq) (congrArg Hypergraph.Inc eq)
    (marchSlash_of_disjoint fun v hv => fun n => n (t (C₀.roots_subset _ hv)))

theorem Single.unique (u : Single G₀ Hot C₀) (h : IsRootedLocation G₀ ℒ)
    (m : C₀ ∈ ℒ) (b : SplitFamily G₀ ℒ X) (z : Junction X Z₀)
    (a : ∀ e ∈ C₀.edgeSet, e ∉ touched G₀ Hot Z₀)
    (i : ι) (n : piece C₀ (X i) ≠ C₀) :
    (piece C₀ (X i)).vertexSet = ∅ ∧ (piece C₀ (X i)).edgeSet = ∅ := by
  have c := (h.isComplemented m).le
  obtain ⟨e,l,k,r⟩ := u.one
  have q : e ∈ C₀.edgeSet := k ▸ mem_singleton _
  obtain ⟨j,g⟩ := b.cover_e _ (c.edgeSet_subset q)
  have t : i ≠ j := fun w => n (u.whole c (b.le _) q (w ▸ g))
  constructor
  · apply eq_empty_of_forall_notMem
    intro v hv
    have y : v ∈ G₀.ends e := by rw [← r,← u.all]; exact hv.1
    have x : v ∈ (X j).ends e := by rw [← (b.le j).ends_eq _ g]; exact y
    exact a _ q ⟨l,v,z i j t v hv.2 ((X j).vertex_mem_of_inc x),y⟩
  apply eq_empty_of_forall_notMem
  intro f hf
  exact n (u.whole c (b.le i) hf.1 hf.2)

theorem null_eq (a : C₀.vertexSet = ∅ ∧ C₀.edgeSet = ∅)
    (b : D₀.vertexSet = ∅ ∧ D₀.edgeSet = ∅) : C₀ = D₀ := by
  have r {G : RootedHypergraph α β} (h : G.vertexSet = ∅) : G.roots = [] := by
    cases q : G.roots with
    | nil => rfl
    | cons v l =>
      have t := G.roots_subset v (by simp [q])
      rw [h] at t
      contradiction
  refine GM20.RootedHypergraph.ext_of (a.1.trans b.1.symm) (a.2.trans b.2.symm) ?_
    ((r a.1).trans (r b.1).symm)
  funext e v
  apply propext
  constructor
  · intro h
    have t := C₀.edge_mem_of_inc h
    rw [a.2] at t
    contradiction
  intro h
  have t := D₀.edge_mem_of_inc h
  rw [b.2] at t
  contradiction

#print axioms Single.unique

end Marked

end Halls

end
end SCG.GMT
