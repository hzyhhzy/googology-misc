import GM.MarkedPieces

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

structure Pos (v : α → Set α) (l r : List α) (D F : Patch α) : Prop where
  size : l.length = r.length
  mem : ∀ (i : ℕ) (hi : i < l.length) (hi' : i < r.length), r[i] ∈ v l[i]
  maps : Set.MapsTo (marchMapSubgraph l r) D.groupings F.groupings

variable {v : α → Set α} {g : β → β} {f f' : β} {S S' : Patchwork Φ α β}
    {X X' : β → RootedHypergraph α β}

theorem EdgeMatch.of (h : R.φ f ≤ T.φ f') (p : Pos v (R.μ f) (T.μ f') (R.Δ f) (T.Δ f')) :
    EdgeMatch R T v f f' := ⟨h,p.size,p.mem,p.maps⟩

theorem pos_of_expansion (h : IsExpansion S S' v g) (m : e ∈ S.dom) :
    Pos v (S.μ e) (S'.μ (g e)) (S.Δ e) (S'.Δ (g e)) :=
  ⟨h.μ_length _ m,h.μ_mem _ m,h.maps_Δ _ m⟩

-- Adapted from GraphMinor/GM20/Section4e.lean (simulated_of_pieces, local match).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
omit [Preorder Ω] [Preorder Φ] in
theorem pos_of_code
    (hP : Pieces N R S X) (hP' : Pieces N T S' X') (he : e ∈ S.G.edgeSet)
    (hfA : f ∈ (X e).edgeSet) (hee : g e ∈ S'.G.edgeSet) (hg : f' ∈ (X' (g e)).edgeSet)
    (p : Pos v (S.μ e) (S'.μ (g e)) (S.Δ e) (S'.Δ (g e)))
    (hc : edgeCode N (X e).roots (R.restrict (X e)) f =
      edgeCode N (X' (g e)).roots (T.restrict (X' (g e))) f') :
    Pos v (R.μ f) (T.μ f') (R.Δ f) (T.Δ f') := by
  have hf := (hP.le _ he).edgeSet_subset hfA
  have hf' := (hP'.le _ hee).edgeSet_subset hg
  have hd : f ∈ R.dom := hP.dom_Q ▸ hf
  have hd' : f' ∈ T.dom := hP'.dom_Q ▸ hf'
  simp only [edgeCode, Prod.mk.injEq] at hc
  have h₁ := R.μ_nodup f hd
  have h₂ : ∀ x ∈ R.μ f, x ∈ (X e).roots := by
    intro x hx
    have h₀ : x ∈ {x | x ∈ R.μ f} := hx
    rw [R.μ_set f hd] at h₀
    exact hP.end_mem_roots he hfA h₀
  have h₃ := T.μ_nodup f' hd'
  have h₄ : ∀ x ∈ T.μ f', x ∈ (X' (g e)).roots := by
    intro x hx
    have h₀ : x ∈ {x | x ∈ T.μ f'} := hx
    rw [T.μ_set _ hd'] at h₀
    exact hP'.end_mem_roots hee hg h₀
  have h₅ : marchCode N (X e).roots (R.μ f) = marchCode N (X' (g e)).roots (T.μ f') := hc.2.2.1
  have h₆ := hc.2.2.2
  rw [Patchwork.restrict_Δ (hP.le _ he) hfA, Patchwork.restrict_Δ (hP'.le _ hee) hg] at h₆
  refine ⟨length_eq_of_code (hP.roots_le _ he) (hP'.roots_le _ hee) h₁ h₃ h₂ h₄ h₅,?_,?_⟩
  · intro i hi hi'
    have hx := h₂ _ (List.getElem_mem hi)
    obtain ⟨j,hj⟩ := exists_index (hP.roots_le _ he) hx
    obtain ⟨y,hy,hyj⟩ := marchCode_forward h₅
      ((length_le_of_subset h₁ h₂).trans (hP.roots_le _ he)) (List.getElem?_eq_getElem hi) hj
    have h₀ : (T.μ f')[i] = y :=
      Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hy)
    rw [h₀]
    rw [hP.roots_A e he] at hj
    rw [hP'.roots_A _ hee] at hyj
    obtain ⟨a,b⟩ := List.getElem?_eq_some_iff.mp hj
    obtain ⟨a',b'⟩ := List.getElem?_eq_some_iff.mp hyj
    have := p.mem j.1 a a'
    rwa [b,b'] at this
  refine mapsTo_of_code (hP.roots_le _ he) (hP'.roots_le _ hee) h₁ h₃ h₂ h₄ ?_ ?_ h₅ h₆
  · rw [R.Δ_verts f hf, R.μ_set f hd]
  · rw [T.Δ_verts _ hf', T.μ_set _ hd']

#print axioms pos_of_code

end Marked

end Halls

end
end SCG.GMT
