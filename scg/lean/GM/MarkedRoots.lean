import GM.MarkedAddRoot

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

def rooted (𝓕 : Set (Form α β)) (k : ℕ) : Set (Form α β) :=
  {W | W.base.G.roots.length = k ∧ ∃ B ∈ 𝓕, SameBase B.base W.base ∧ W.marks = B.marks}

def changeRoots (𝓕 : Set (Form α β)) (k : ℕ) : Set (Form α β) :=
  {W | W.base.G.roots.length ≤ k ∧ ∃ B ∈ 𝓕, SameBase B.base W.base ∧ W.marks = B.marks}

-- Adapted from GraphMinor/GM20/Section4a.lean (theorem_4_5_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem Rated.roots (h : Rated 𝓕) (a : ∀ W ∈ 𝓕, IsActive W.base) (K : ℕ) :
    Rated (changeRoots 𝓕 K) := by
  have z : ∀ k, Rated (rooted 𝓕 k) := by
    intro k
    induction k with
    | zero =>
      refine h.clear.mono ?_
      rintro W ⟨g,w⟩
      exact ⟨List.length_eq_zero_iff.mp g,w⟩
    | succ k ih =>
      obtain ⟨N,d⟩ := theorem_4_1_proof ih.static
      refine (Rated.iUnion_lt (F := Marked.add (rooted 𝓕 k)) N (fun i _ => ih.add i)).mono ?_
      rintro W ⟨g,B,m,b,l⟩
      obtain ⟨r,v,e⟩ : ∃ r v, W.base.G.roots = r ++ [v] := by
        rcases List.eq_nil_or_concat W.base.G.roots with h|⟨r,v,p⟩
        · simp [h] at g
        exact ⟨r,v,by simpa using p⟩
      have n : r.Nodup := by
        have p := W.base.G.roots_nodup
        rw [e] at p
        exact (List.nodup_append.mp p).1
      have y : ∀ w ∈ r, w ∈ W.base.G.vertexSet :=
        fun w h => W.base.G.roots_subset w (by simp [e,h])
      let T : Form α β := ⟨W.base.reroot r n y,W.marks,W.subset⟩
      have q : SameBase W.base T.base := ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      have t : T ∈ rooted 𝓕 k := by
        refine ⟨?_,B,m,b.trans q,l⟩
        change r.length = k
        simpa [e] using g
      obtain ⟨f,p,hf⟩ := same_active b (a _ m) v (W.base.G.roots_subset v (by simp [e]))
      have u : v ∈ T.base.μ f := by
        change v ∈ {x | x ∈ T.base.μ f}
        rw [T.base.μ_set f p]
        exact hf
      obtain ⟨i,hi,hr⟩ := List.getElem_of_mem u
      have r₀ : i < N := hi.trans_le (d T.base (mem_image_of_mem _ t) f p)
      simp only [mem_iUnion,exists_prop]
      exact ⟨i,r₀,T,t,q.symm,rfl,v,f,e,p,List.getElem?_eq_some_iff.mpr ⟨hi,hr⟩⟩
  refine (Rated.iUnion_lt (F := rooted 𝓕) (K+1) (fun i _ => z i)).mono ?_
  rintro W ⟨g,w⟩
  simp only [mem_iUnion,exists_prop]
  exact ⟨_,Nat.lt_succ_of_le g,rfl,w⟩

#print axioms Rated.roots

end Marked

end Halls

end
end SCG.GMT
