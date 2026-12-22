import GM.MarkedPointPrice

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

def Restore (𝓕 : Set (Form α β)) (B : Form α β) (W : Set α) :=
  B.base.dom = B.base.G.edgeSet ∧ W.Finite ∧ W ⊆ B.base.G.vertexSet ∧
  (∃ Q ∈ 𝓕, Q.marks = B.marks ∧ IsCompletionOf Q.base (B.base.slash W)) ∧
  ∀ e ∈ B.marks, ∀ v ∈ W, ¬B.base.G.Inc e v

def restore (𝓕 : Set (Form α β)) (θ : ℕ) := {B | ∃ W, Restore 𝓕 B W ∧ W.ncard ≤ θ}

def raised (𝓕 : Set (Form α β)) (n : ℕ) := {B | ∃ W, Restore 𝓕 B W ∧ W.ncard = n}

-- Adapted from GraphMinor/GM20/Section4d.lean (theorem_4_9_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem Rated.restore (h : Rated 𝓕) (θ : ℕ) : Rated (Marked.restore 𝓕 θ) := by
  have hn : ∀ n, Rated (raised 𝓕 n) := by
    intro n
    induction n with
    | zero =>
      apply h.transfer 0
      rintro B ⟨W,⟨-,f,_,⟨Q,m,r,c⟩,_⟩,n⟩
      have e : W = ∅ := (Set.ncard_eq_zero f).mp n
      subst W
      exact ⟨Q,m,c.trans (slash_empty _),by rw [r]; exact Leaves.refl _⟩
    | succ n ih =>
      obtain ⟨K₀,hK₀⟩ := ih.static.completions.exists_roots_le
      refine (Rated.iUnion_lt (F := fun p => Marked.plusOne (raised 𝓕 n) p (K₀+1)) (K₀+2)
        (fun p _ => ih.plusOne p _ (fun P m => Nat.succ_le_succ
          (hK₀ P ⟨P,m,IsCompletionOf.refl _⟩)))).mono ?_
      rintro B ⟨W,⟨hdom,hW,hsub,⟨P₁,hP₁,r,hc'⟩,a⟩,hc⟩
      let P₂ := B.base
      obtain ⟨v,hvW⟩ : W.Nonempty := by
        rw [← Set.ncard_pos hW, hc]
        omega
      let C : Form α β := ⟨P₂.slash {v},B.marks,B.subset⟩
      have hmem : C ∈ raised 𝓕 n := by
        refine ⟨W \ {v},⟨hdom,hW.subset sdiff_subset,?_,⟨P₁,hP₁,r,?_⟩,?_⟩,?_⟩
        · exact fun x hx ↦ ⟨hsub hx.1,hx.2⟩
        · have e : ({v} : Set α) ∪ W \ {v} = W := by
            rw [Set.union_sdiff_self,Set.union_eq_self_of_subset_left
              (singleton_subset_iff.mpr hvW)]
          have := (slash_slash P₂ {v} (W \ {v})).symm
          rw [e] at this
          exact hc'.trans this
        · exact fun e j x y u => a e j x y.1 u.1
        rw [Set.ncard_sdiff (singleton_subset_iff.mpr hvW) (Set.finite_singleton v),
          hc,Set.ncard_singleton]
        rfl
      have hslash : P₂.slash {v} ∈ GM20.completions Unit (covers (raised 𝓕 n)) :=
        ⟨_,mem_image_of_mem _ hmem, IsCompletionOf.refl _⟩
      have hp : ∃ Q ∈ raised 𝓕 n, Q.marks = B.marks ∧ IsCompletionOf Q.base (P₂.slash {v}) :=
        ⟨C,hmem,rfl,IsCompletionOf.refl _⟩
      have hx := fun e k => a e k v hvW
      have hlen : P₂.G.roots.length ≤ K₀ + 1 := by
        have h₁ := length_le_of_marchSlash P₂.G.roots_nodup v
        have h₂ := hK₀ _ hslash
        exact h₁.trans (Nat.succ_le_succ h₂)
      have hv : v ∈ P₂.G.vertexSet := hsub hvW
      simp only [mem_iUnion, exists_prop]
      by_cases hroot : v ∈ P₂.G.roots
      · obtain ⟨p,hp',hpv⟩ := List.getElem_of_mem hroot
        exact ⟨p,by omega,hdom,v,hv,hp,Or.inl (List.getElem?_eq_some_iff.mpr ⟨hp',hpv⟩),hx⟩
      exact ⟨K₀+1,by omega,hdom,v,hv,hp,Or.inr ⟨rfl,hroot⟩,hx⟩
  refine (Rated.iUnion_lt (F := raised 𝓕) (θ+1) fun i _ => hn i).mono ?_
  rintro B ⟨W,d,n⟩
  simp only [mem_iUnion, exists_prop]
  exact ⟨W.ncard,Nat.lt_succ_of_le n,W,d,rfl⟩

#print axioms Rated.restore

end Marked

end Halls

end
end SCG.GMT
