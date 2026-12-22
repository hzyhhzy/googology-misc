import GM.MarkedSlashOne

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

-- Adapted from GraphMinor/GM20/Section4d.lean (wellBehaved_oneSlash).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem Rated.plusOne (h : Rated 𝓕) (p K : ℕ)
    (hK : ∀ P ∈ covers 𝓕, P.G.roots.length + 1 ≤ K) : Rated (Marked.plusOne 𝓕 p K) := by
  refine ⟨(wellBehaved_oneSlash h.static p K hK).mono ?_,?_⟩
  · rintro _ ⟨W,⟨m,v,y,⟨B,l,_,a⟩,b,_⟩,rfl⟩
    exact ⟨m,v,y,⟨_,mem_image_of_mem _ l,a⟩,b⟩
  obtain ⟨N,hN⟩ := theorem_4_1_proof h.static
  intro j P Ω I _ w A Y U D n a G M u c
  have : WellQuasiOrderedLE (StepLabel Ω (N+1)) := wqo_stepLabel w _
  apply h.bridge n (a.join (ticket_price a.paid (N+1)))
    (fun i S L => L = M i ∧ LiftPoint p K (G i) (M i) (N+1) S)
  · intro s i d
    obtain ⟨W,⟨hdom,v,hv,⟨B,m,g,hc⟩,hpos,none⟩,hQ,r⟩ := c s i d
    let Q := G i
    have t : B.base ∈ covers 𝓕 := mem_image_of_mem _ m
    have hc' : IsCompletionOf B.base (Q.slash {v}) := hc.trans (hQ.slash _)
    let S := (Q.slash {v}).relabel
      (stepLabel Q (Q.slash {v}) v {e | Q.G.Inc e v} (N+1))
    have dr : Disjoint (M i) {e | Q.G.Inc e v} := by
      refine Set.disjoint_left.mpr fun e b y => none e (r.sub b) ?_
      change Q.G.Inc e v at y
      rw [← hQ.G_eq]
      exact y
    have new : NewPoint Q (N+1) S v {e | Q.G.Inc e v} := by
      refine ⟨vertexStep_slash Q _ (hQ.sameBase.vertexSet_eq ▸ hv)
        (hQ.dom_eq.trans (hdom.trans hQ.sameBase.edgeSet_eq.symm)) ?_,fun _ => rfl⟩
      intro e he
      have hd : e ∈ B.base.dom := by rw [← hc'.dom_eq]; exact he
      have h₂ : (Q.slash {v}).μ e = B.base.μ e := hc'.μ_eq hd
      have h₃ := hN _ t e hd
      rw [← h₂] at h₃
      exact Nat.succ_le_succ h₃
    refine ⟨S,M i,⟨B,m,hc'.trans (isCompletionOf_relabel _ _),by rw [g]; exact r⟩,
      new.valid A (u _ _ d) dr,rfl,v,dr,new,?_,?_,rfl,rfl⟩
    · rw [hQ.G_eq]
      exact hpos
    have h₁ := length_le_of_marchSlash Q.G.roots_nodup v
    have h₂ : (Q.slash {v}).G.roots = B.base.G.roots := congrArg (·.roots) hc'.G_eq
    have h₃ := hK _ t
    rw [← h₂] at h₃
    exact h₁.trans h₃
  rintro i k S T _ _ ⟨rfl,b⟩ ⟨rfl,b'⟩ ⟨t,m,z⟩
  exact ⟨t,m,(b.turn A m).back b' z⟩

#print axioms Rated.plusOne

end Marked

end Halls

end
end SCG.GMT
