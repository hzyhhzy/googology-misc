import GM.MarkedSplit
import GM.MarkedLoss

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

-- Adapted from GraphMinor/GM20/Section5f.lean (exists_condensation).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem marked_condensation [Infinite β] [Finite ι] {P : UnlabeledPatchwork α β}
    (p : Sparse P.G Hot) (z : Junction X Z₀) (w : Z₀.Finite)
    (k : 2 * Z₀.ncard + 1 ≤ K) (hS : SplitFamily P.G ℒ X) (hfine : IsFine P.G ℒ)
    (h : Stamped P Hot ℒ W) :
    ∃ W', Stamped P Hot (splitSet ℒ X) W' ∧ Chopped W W' K := by
  classical
  obtain ⟨e,hQ,marked⟩ := h
  let Q := W.base
  change IsPatchworkHeart P ℒ e Q at hQ
  have hloc := hQ.isRootedLocation
  have hne : Nonempty (RootedHypergraph α β) := ⟨P.G⟩
  have hne' : Nonempty β := inferInstance
  have hfin := hQ.finite hfine
  have hfine' := isFine_splitSet hS hfine
  have hloc' := isRootedLocation_splitSet hS hloc
  obtain ⟨e', he'⟩ := exists_injOn_of_finite (δ := β) (finite_splitSet (A := X) hfin)
  obtain ⟨Q', hQ'⟩ := exists_heart hloc' hfine' (finite_splitSet hfin) he'
  let B := {C ∈ splitSet ℒ X | Single P.G Hot C}
  have sub : e' '' B ⊆ Q'.G.edgeSet := by
    rw [hQ'.edgeSet_eq_image hfine']
    exact image_mono fun _ m => m.1
  let W' : Form α β := ⟨Q',e' '' B,sub⟩
  refine ⟨W',⟨e',hQ',?_⟩,?_⟩
  · rintro _ ⟨C,m,rfl⟩
    exact ⟨_,m.1,rfl,m.2⟩
  unfold Chopped
  rw [show W'.base = Q' from rfl]
  rw [show W.base = Q from rfl]
  -- Each piece has one owner.
  have hown : ∀ L : RootedHypergraph α β, ∃ C, L ∈ splitSet ℒ X →
      C ∈ ℒ ∧ ∃ i, L = piece C (X i) := by
    intro L
    by_cases hL : L ∈ splitSet ℒ X
    · obtain ⟨C, hC, i, h⟩ := hL
      exact ⟨C, fun _ ↦ ⟨hC, i, h⟩⟩
    · exact ⟨L, fun h ↦ absurd h hL⟩
  choose own hown using hown
  let part : RootedHypergraph α β → Set (RootedHypergraph α β) :=
    fun C ↦ {L ∈ splitSet ℒ X | own L = C}
  have hpart : ∀ {C L}, L ∈ part C → C ∈ ℒ ∧ ∃ i, L = piece C (X i) := by
    rintro C L ⟨h₁, rfl⟩
    exact hown L h₁
  let inv : β → RootedHypergraph α β := Function.invFunOn e ℒ
  have hinv : ∀ {C}, C ∈ ℒ → inv (e C) = C := fun hC ↦
    hQ.injOn_newEdge (Function.invFunOn_mem ⟨_, hC, rfl⟩) hC (Function.invFunOn_eq ⟨_, hC, rfl⟩)
  let R : β → RootedHypergraph α β := fun g ↦ heartPart Q' (e' '' part (inv g)) (inv g)
  have hsubE : ∀ C, e' '' part C ⊆ Q'.G.edgeSet := by
    rintro C _ ⟨L, hL, rfl⟩
    rw [hQ'.edgeSet_eq_image hfine']
    exact ⟨L, hL.1, rfl⟩
  have hRE : ∀ C, (heartPart Q' (e' '' part C) C).edgeSet = e' '' part C := fun C ↦
    inter_eq_left.mpr (hsubE C)
  have hRV : ∀ {C}, C ∈ ℒ → (heartPart Q' (e' '' part C) C).vertexSet = C.rootSet := by
    intro C hC
    refine subset_antisymm ?_ subset_union_left
    rintro v (h | ⟨_, ⟨L, hL, rfl⟩, hinc⟩)
    · exact h
    · obtain ⟨-, i, rfl⟩ := hpart hL
      obtain ⟨L', hL', h₁, h₂⟩ := (hQ'.inc_iff hfine').mp hinc
      have := he' hL' hL.1 h₁
      subst this
      exact (mem_piece_rootSet.mp h₂).1
  have hRle : ∀ {C}, C ∈ ℒ → (heartPart Q' (e' '' part C) C).toHypergraph ≤ Q'.G.toHypergraph := by
    intro C hC
    refine ⟨?_, inter_subset_right, fun f hf ↦ ?_⟩
    · intro v hv
      rw [hRV hC] at hv
      rw [hQ'.vertexSet_eq, core_splitSet hS]
      exact root_mem_core hloc hC hv
    · ext v
      exact ⟨fun h ↦ ⟨hf.1, h⟩, fun h ↦ h.2⟩
  refine ⟨?_, hQ'.roots_eq.trans hQ.roots_eq.symm |>.symm, ?_, ?_, R, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ.vertexSet_eq, hQ'.vertexSet_eq, core_splitSet hS]
  · rw [hQ.dom_eq_image hfine, hQ.edgeSet_eq_image hfine]
  · rw [hQ'.dom_eq_image hfine', hQ'.edgeSet_eq_image hfine']
  · intro g hg
    rw [hQ.edgeSet_eq_image hfine] at hg
    obtain ⟨C, hC, rfl⟩ := hg
    simp only [R, hinv hC]
    refine ⟨hRle hC, ?_, ?_⟩
    · rw [hRV hC, hQ.ends_newEdge hC]
    · rw [hQ.μ_newEdge hC]
      rfl
  · rw [hQ'.edgeSet_eq_image hfine']
    ext f
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨g, -, hf⟩
      obtain ⟨⟨L, hL, rfl⟩, -⟩ := hf
      exact ⟨L, hL.1, rfl⟩
    · rintro ⟨L, hL, rfl⟩
      have hC := (hown L hL).1
      refine ⟨e (own L), ?_, ?_⟩
      · rw [hQ.edgeSet_eq_image hfine]
        exact ⟨_, hC, rfl⟩
      · have hR : R (e (own L)) = heartPart Q' (e' '' part (own L)) (own L) := by
          simp only [R, hinv hC]
        rw [hR, hRE]
        exact ⟨L, ⟨hL, rfl⟩, rfl⟩
  · intro g hg g' hg' hne
    rw [hQ.edgeSet_eq_image hfine] at hg hg'
    obtain ⟨C, hC, rfl⟩ := hg
    obtain ⟨C', hC', rfl⟩ := hg'
    have hCC : C ≠ C' := fun h ↦ hne (by rw [h])
    simp only [R, hinv hC, hinv hC', hRE]
    rw [Set.disjoint_left]
    rintro _ ⟨L, hL, rfl⟩ ⟨L', hL', heq⟩
    have := he' hL'.1 hL.1 heq
    subst this
    exact hCC (hL.2.symm.trans hL'.2)
  · intro g hg K hK
    rw [hQ.edgeSet_eq_image hfine] at hg
    obtain ⟨C, hC, rfl⟩ := hg
    have hK' : IsFeasibleGrouping (P.restrict C) K := by
      rw [hQ.Δ_newEdge hC] at hK
      exact hK
    have hR : R (e C) = heartPart Q' (e' '' part C) C := by
      simp only [R, hinv hC]
    rw [hR]
    have hcC := hloc.isComplemented hC
    refine feasible_of_split (C := C) (R := heartPart Q' (e' '' part C) C) rfl (hRE C) (hRle hC) ?_
      (he'.mono fun L hL ↦ hL.1) hcC.le ?_ ?_ ?_ ?_ (hRV hC) hK'
    · exact fun L hL ↦ hQ'.Δ_newEdge hL.1
    · intro L hL
      obtain ⟨-, i, rfl⟩ := hpart hL
      exact GM10.inter_le_left hcC.le (hS.le i)
    · intro L hL v
      obtain ⟨-, i, rfl⟩ := hpart hL
      rw [mem_piece_rootSet]
      exact and_congr_right fun hv ↦ ⟨fun h ↦ ⟨C.roots_subset v hv, h⟩, fun h ↦ h.2⟩
    · intro L hL L' hL' hLL v hv hv'
      obtain ⟨-, i, rfl⟩ := hpart hL
      obtain ⟨-, j, rfl⟩ := hpart hL'
      have hij : i ≠ j := fun h ↦ hLL (by rw [h])
      exact mem_piece_rootSet.mpr ⟨hS.sep C hC i j hij v hv.1 hv.2 hv'.2, hv.2⟩
    · intro f hf
      obtain ⟨i, hi⟩ := hS.cover_e f (hcC.le.edgeSet_subset hf)
      have hL : piece C (X i) ∈ splitSet ℒ X := ⟨C, hC, i, rfl⟩
      refine ⟨piece C (X i), ⟨hL, ?_⟩, hf, hi⟩
      obtain ⟨hown₁, j, hj⟩ := hown _ hL
      by_contra hCC
      have key : ∀ D, D = piece (own (piece C (X i))) (X j) → f ∈ D.edgeSet →
          f ∈ (own (piece C (X i))).edgeSet := by
        rintro _ rfl h
        exact h.1
      have hf' := key _ hj ⟨hf, hi⟩
      exact ((hloc.le_complement hC hown₁ (Ne.symm hCC)).edgeSet_subset hf).2 hf'

  · obtain ⟨E,l,n,o⟩ := lost p hfin hloc hS z w hown
    refine ⟨W.marks \ e '' E,⟨sdiff_subset,?_⟩,?_⟩
    · have f := hfin.subset l
      refine (Set.ncard_le_ncard (t := e '' E) ?_ (f.image e)).trans
        ((Set.ncard_image_le f).trans (n.trans k))
      intro g j
      exact not_not.mp fun a => j.2 ⟨j.1,a⟩
    intro g j
    obtain ⟨C,m,rfl,r⟩ := marked _ j.1
    have a := r.member hloc m hS
    have c : part C = {C} := o C m r (fun d => j.2 ⟨C,d,rfl⟩)
    refine ⟨e' C,⟨C,⟨a,r⟩,rfl⟩,?_,(hQ'.μ_newEdge a).trans (hQ.μ_newEdge m).symm,
      (hQ'.Δ_newEdge a).trans (hQ.Δ_newEdge m).symm⟩
    simp only [R,hinv m,hRE]
    rw [c,Set.image_singleton]

#print axioms marked_condensation

end Marked

end Halls

end
end SCG.GMT
