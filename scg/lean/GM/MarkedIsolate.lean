import GM.MarkedRefine
import GM.MarkedLift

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

def Covers (𝓕 : Set (Form α β)) (θ : ℕ) (P : UnlabeledPatchwork α β) (Hot : Set β) :=
  ∀ t (𝒯 : Set (Hypergraph α β × Hypergraph α β)), IsTangle P.G.toHypergraph t 𝒯 → θ ≤ t →
    ∃ W ⊆ P.G.vertexSet, W.ncard < θ ∧ ∃ L : Set (RootedHypergraph α β),
      IsFine (P.G.slash W) L ∧
      GM20.IsLinkedTo (P.G.slash W) (quotientTangle P.G.toHypergraph 𝒯 W) L ∧
      ∃ Q ∈ 𝓕, Lit P Hot W L Q

def Capture (𝓕 : Set (Form α β)) (θ : ℕ) (P : UnlabeledPatchwork α β) (Hot : Set β) :=
  ∃ (Λ : Type) (_ : LinearOrder Λ) (lam : Hypergraph α β × Hypergraph α β → Λ),
    IsTieBreaker P.G.toHypergraph lam ∧
    ∀ t (𝒯 : Set (Hypergraph α β × Hypergraph α β)), θ ≤ t → IsTangle P.G.toHypergraph t 𝒯 →
      ∃ L, IsFine P.G L ∧ IsRootedLocation P.G L ∧
        Isolates P.G.toHypergraph lam θ 𝒯 (rootedLocationToLocation P.G L) ∧
        ∃ Q ∈ 𝓕, Stamped P Hot L Q

-- Adapted from GraphMinor/GM20/Section6d.lean (theorem_6_3_of_edges).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem isolate [Infinite β] (p : Rated 𝓕) (l : 1 ≤ θ) :
    ∃ 𝓢 : Set (Form α β), Rated 𝓢 ∧
      ∀ (A : UnlabeledPatchwork α β) (Hot : Set β), IsFree A → IsRootless A →
        A.IsRemovable → A.G.edgeSet.Nonempty → Sparse A.G Hot →
        (∀ v ∈ A.G.vertexSet, ∃ e, A.G.Inc e v) →
        Covers 𝓕 θ A Hot → Capture 𝓢 (θ^2) A Hot := by
  obtain ⟨𝓢,z,h⟩ := refinement (p.restore θ) l
  refine ⟨𝓢,z,?_⟩
  rintro M Hot free r b ⟨f,hf⟩ sp active d
  obtain ⟨v,hv⟩ := exists_isIndependentWeight M.G.toHypergraph
  let lam := edgeBasedLam M.G.toHypergraph f v
  have w : IsDefinedBy M.G.toHypergraph lam f v := ⟨hf,hv,fun _ _ _ => rfl⟩
  have tb := isTieBreaker_of_isDefinedBy w
  refine ⟨_,inferInstance,lam,tb,?_⟩
  intro t 𝒯 e c
  have ct := c.truncation l ((Nat.le_self_pow two_ne_zero _).trans e)
  obtain ⟨W,hW,k,L,u,y,q⟩ := d θ _ ct le_rfl
  obtain ⟨B,m,lit⟩ := q
  obtain ⟨e₀,heart,_⟩ := id lit
  have hvW : W.Finite := M.G.vertexSet_finite.subset hW
  let j := hvW.toFinset.toList
  have nj : j.Nodup := Finset.nodup_toList _
  have hset : ∀ a, a ∈ j ↔ a ∈ W := by simp [j]
  have loc := heart.isRootedLocation
  let L' := liftRooted M.G nj '' L
  have m' := isRootedLocation_lift (hl := nj) loc hset hW
  have i : ∀ C ∈ L', W ⊆ C.rootSet := by
    rintro _ ⟨C,u,rfl⟩ x xw
    exact (mem_liftRooted_rootSet' (loc.isComplemented u).le hset).mpr (Or.inr xw)
  have eq : locationSlash L' W = L := by
    ext C
    constructor
    · rintro ⟨_,⟨D,a,rfl⟩,rfl⟩
      change (liftRooted M.G nj D).slash W ∈ L
      rwa [slash_liftRooted (loc.isComplemented a).le hset]
    intro a
    exact ⟨_,⟨C,a,rfl⟩,slash_liftRooted (loc.isComplemented a).le hset⟩
  have d : GM20.IsLinkedTo (M.G.slash W)
      (quotientTangle M.G.toHypergraph (truncation 𝒯 θ) W) (locationSlash L' W) := by
    rw [eq]
    exact y
  obtain ⟨o,d'⟩ := linked_truncation ct m' i d
  have iso := theorem_6_2_proof c w m' o i d'
  let U : Set (α ⊕ β) := Sum.inl '' W ∪ {Sum.inr f}
  have hu : U ⊆ zSet M.G.toHypergraph := by
    rintro _ (⟨x,a,rfl⟩|rfl)
    · exact Or.inl ⟨x,hW a,rfl⟩
    exact Or.inr ⟨f,hf,rfl⟩
  have small : U.ncard ≤ θ := by
    have hfW : W.Finite := M.G.vertexSet_finite.subset hW
    have h₁ := Set.ncard_union_le (Sum.inl '' W : Set (α ⊕ β)) {Sum.inr f}
    have h₂ := Set.ncard_image_le (f := (Sum.inl : α → α ⊕ β)) hfW
    rw [Set.ncard_singleton] at h₁
    unfold U
    omega
  have o' := tidy_modulo Hot c ((Nat.le_self_pow two_ne_zero _).trans e) loc hset hW iso
  have t' := tidy_fine (hl := nj) Hot active loc u hset hW
  have y' := lift (hl := nj) free hW k hset u active m lit
  exact h M Hot _ lam 𝒯 t U _ tb c e hu small sp r b t' o' y'

#print axioms isolate

end Marked

end Halls

end
end SCG.GMT
