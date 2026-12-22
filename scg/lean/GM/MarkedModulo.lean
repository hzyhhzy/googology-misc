import GM.MarkedTidy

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

theorem tidy_location (Hot : Set β) (a : IsRootedLocation (G₀.slash Z₀) ℒ)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) (w : Z₀ ⊆ G₀.vertexSet) :
    IsRootedLocation G₀ (tidy G₀ Hot hl '' ℒ) where
  isComplemented := by
    rintro _ ⟨C,m,rfl⟩
    exact tidy_loc _ (a.isComplemented m) z w
  le_complement := by
    rintro _ ⟨C,m,rfl⟩ _ ⟨D,n,rfl⟩ g
    have h := isRootedLocation_lift (hl := hl) a z w
    have r : liftRooted G₀ hl C ≠ liftRooted G₀ hl D := by
      intro x
      have y := congrArg (fun B : RootedHypergraph α β => B.slash Z₀) x
      change (liftRooted G₀ hl C).slash Z₀ = (liftRooted G₀ hl D).slash Z₀ at y
      rw [slash_liftRooted (a.isComplemented m).le z,
        slash_liftRooted (a.isComplemented n).le z] at y
      exact g (by rw [y])
    have q := h.le_complement ⟨C,m,rfl⟩ ⟨D,n,rfl⟩ r
    rw [complement_toHypergraph] at q ⊢
    exact (tidy_le _ (a.isComplemented m) z w).trans
      (q.trans (tidy_complement _ (a.isComplemented n) z w))

theorem tidy_fine (Hot : Set β) (k : ∀ v ∈ G₀.vertexSet, ∃ e, G₀.Inc e v)
    (a : IsRootedLocation (G₀.slash Z₀) ℒ) (d : IsFine (G₀.slash Z₀) ℒ)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) (w : Z₀ ⊆ G₀.vertexSet) :
    IsFine G₀ (tidy G₀ Hot hl '' ℒ) := by
  have f : ∀ e ∈ G₀.edgeSet, ∃ C ∈ tidy G₀ Hot hl '' ℒ, e ∈ C.edgeSet := by
    intro e r
    obtain ⟨C,m,y⟩ := d.2 e r
    exact ⟨_,⟨C,m,rfl⟩,by rw [tidy_edges]; exact y⟩
  refine ⟨?_,f⟩
  intro v r
  obtain ⟨e,i⟩ := k v r
  obtain ⟨C,m,y⟩ := f e (G₀.edge_mem_of_inc i)
  have b := ((tidy_location Hot a z w).isComplemented m).le
  have q : v ∈ G₀.ends e := i
  rw [b.ends_eq _ y] at q
  exact ⟨C,m,C.vertex_mem_of_inc q⟩

theorem tidy_modulo {Λ : Type} [LinearOrder Λ] {lam : Hypergraph α β × Hypergraph α β → Λ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {U : Set (α ⊕ β)}
    (Hot : Set β) (t : IsTangle G₀.toHypergraph K 𝒯) (o : θ ≤ K)
    (a : IsRootedLocation (G₀.slash Z₀) ℒ)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) (w : Z₀ ⊆ G₀.vertexSet)
    (j : IsolatesModulo lam 𝒯 U θ G₀ (liftRooted G₀ hl '' ℒ)) :
    IsolatesModulo lam 𝒯 U θ G₀ (tidy G₀ Hot hl '' ℒ) := by
  have r := tidy_location (hl := hl) Hot a z w
  have k : ∀ ⦃C⦄, C ∈ tidy G₀ Hot hl '' ℒ → C.rootSet.ncard < θ := by
    rintro _ ⟨C,m,rfl⟩
    exact (Set.ncard_le_ncard (tidy_roots _ (a.isComplemented m).le z)
      (List.finite_toSet _)).trans_lt (j.order_lt ⟨C,m,rfl⟩)
  refine ⟨r,k,?_,?_⟩
  · rintro _ ⟨_,⟨C,m,rfl⟩,rfl⟩
    have h := r.isComplemented (mem_image_of_mem _ m)
    rcases t.axiom1 (isSeparation_complement h)
        (separationOrder_complement_le.trans_lt ((k (mem_image_of_mem _ m)).trans_le o)) with u | u
    · exact u
    have b := j.subset ⟨_,⟨C,m,rfl⟩,rfl⟩
    exact (not_le_of_mem_tangle t b u (tidy_le Hot (a.isComplemented m) z w)).elim
  rintro _ ⟨C,m,rfl⟩ k' 𝒯' t' o' v D F y
  by_cases d : Single G₀ Hot C
  · rw [tidy,ite_eq_left d] at v
    apply (t'.axiom3 v _).elim
    refine subset_antisymm (complementHypergraph_le
      (show IsComplemented G₀ C from by
        have x := tidy_loc (hl := hl) Hot (a.isComplemented m) z w
        rwa [tidy,ite_eq_left d] at x)).vertexSet_subset ?_
    intro x b
    by_cases e : x ∈ C.vertexSet
    · exact Or.inr ⟨b,d.all ▸ e⟩
    exact Or.inl ⟨b,e⟩
  rw [tidy,ite_eq_right d] at v ⊢
  exact j.distinction (mem_image_of_mem _ m) t' o' v y

#print axioms tidy_modulo

end Marked

end Halls

end
end SCG.GMT
