import HardyGM.FlexProcedure
import HardyGM.FlexDivide
import HardyGM.FlexSeparators
import HardyGM.FlexCollect

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

theorem refine_at [Infinite β] (𝓕 : ℕ → Set (Form α β)) {θ : ℕ}
    (hθ : 1 ≤ θ) (z : ℕ) :
    ∀ (P : UnlabeledPatchwork α β) (Hot : Set β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        Within P.G z → W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → Sparse P.G Hot → IsRootless P → P.IsRemovable → IsFine P.G ℒ →
        IsolatesModulo lam 𝒯 W θ P.G ℒ → (∃ Q ∈ Marked.restore (𝓕 z) θ, Marked.Stamped P Hot ℒ Q) →
        ∃ ℒ' : Set (RootedHypergraph α β), IsFine P.G ℒ' ∧ IsRootedLocation P.G ℒ' ∧
          Isolates P.G.toHypergraph lam (θ ^ 2) 𝒯 (rootedLocationToLocation P.G ℒ') ∧
          ∃ Q ∈ result 𝓕 θ z, Marked.Stamped P Hot ℒ' Q := by
  intro P Hot Λ _ lam 𝒯 θ₀ W ℒ hTB h𝒯 hθ₀ small hWG hWθ sp hr hrem hfine hiso hheart
  obtain ⟨ℒ₁, W', hW', hS₁, hh₁, hM₁⟩ := separate_at hθ P Hot Λ lam 𝒯 θ₀ W ℒ hTB h𝒯 hθ₀ hWG hWθ hfine hiso hheart
  have hWfin : W.Finite := (finite_zSet _).subset hWG
  have a := hW'.trans hWG
  have b := (Set.ncard_le_ncard hW' hWfin).trans hWθ
  obtain ⟨ℒ₂, hS₂, hh₂, hM₂⟩ := divide_at θ P Hot Λ lam 𝒯 θ₀ W' ℒ₁ hTB h𝒯 hθ₀ a b sp hrem hS₁ hh₁ hM₁
  obtain ⟨Q,m,r⟩ := hh₂
  have v : Q.base.G.edgeSet.ncard ≤ z :=
    (heart_size small r.choose_spec.1).2
  have y : Q ∈ splitAt (planOne 𝓕 θ) (2*θ^2+1) z := ⟨m,v⟩
  exact collect_at hθ P Hot Λ lam 𝒯 θ₀ W' ℒ₂ hTB h𝒯 hθ₀ a b hr hrem hS₂
    ⟨Q,y,r⟩ hM₂

#print axioms refine_at

def AtOrder (𝓕 : Set (Form α β)) (θ : ℕ) (P : UnlabeledPatchwork α β) (Hot : Set β) :=
  ∀ 𝒯 : Set (Hypergraph α β × Hypergraph α β), IsTangle P.G.toHypergraph θ 𝒯 →
    ∃ W ⊆ P.G.vertexSet, W.ncard < θ ∧ ∃ L : Set (RootedHypergraph α β),
      IsFine (P.G.slash W) L ∧
      GM20.IsLinkedTo (P.G.slash W) (quotientTangle P.G.toHypergraph 𝒯 W) L ∧
      ∃ Q ∈ 𝓕, Lit P Hot W L Q

theorem capture_at [Infinite β] {θ : ℕ} (𝓕 : ℕ → Set (Form α β)) (l : 1 ≤ θ) (z : ℕ) :
    ∀ (A : UnlabeledPatchwork α β) (Hot : Set β), IsFree A → IsRootless A →
      A.IsRemovable → A.G.edgeSet.Nonempty → Sparse A.G Hot →
      (∀ v ∈ A.G.vertexSet, ∃ e, A.G.Inc e v) → Within A.G z →
      AtOrder (𝓕 z) θ A Hot → Capture (result 𝓕 θ z) (θ^2) A Hot := by
  rintro M Hot free r b ⟨f,hf⟩ sp active size d
  obtain ⟨v,hv⟩ := exists_isIndependentWeight M.G.toHypergraph
  let lam := edgeBasedLam M.G.toHypergraph f v
  have w : IsDefinedBy M.G.toHypergraph lam f v := ⟨hf,hv,fun _ _ _ => rfl⟩
  have tb := isTieBreaker_of_isDefinedBy w
  refine ⟨_,inferInstance,lam,tb,?_⟩
  intro t 𝒯 e c
  have ct := c.truncation l ((Nat.le_self_pow two_ne_zero _).trans e)
  obtain ⟨W,hW,k,L,u,y,q⟩ := d _ ct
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
  exact refine_at 𝓕 l z M Hot _ lam 𝒯 t U _ tb c e size hu small sp r b t' o' y'

#print axioms capture_at

end Flex
end
end SCG.Hardy
