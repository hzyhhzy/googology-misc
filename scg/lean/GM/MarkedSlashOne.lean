import GM.MarkedNewPoint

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

def plusOne (𝓕 : Set (Form α β)) (p K : ℕ) := {W : Form α β |
  W.base.dom = W.base.G.edgeSet ∧ ∃ v ∈ W.base.G.vertexSet,
    (∃ B ∈ 𝓕, B.marks = W.marks ∧ IsCompletionOf B.base (W.base.slash {v})) ∧
    (W.base.G.roots[p]? = some v ∨ (p = K ∧ v ∉ W.base.G.roots)) ∧
    ∀ e ∈ W.marks, ¬W.base.G.Inc e v}

def LiftPoint (p K : ℕ) (Q : Patchwork Ω α β) (J : Set β) (N : ℕ)
    (S : Patchwork (StepLabel Ω N) α β) :=
  ∃ v, Disjoint J {e | Q.G.Inc e v} ∧ NewPoint Q N S v {e | Q.G.Inc e v} ∧
    (Q.G.roots[p]? = some v ∨ (p = K ∧ v ∉ Q.G.roots)) ∧ Q.G.roots.length ≤ K ∧
    S.G.roots = marchSlash Q.G.roots {v} ∧ S.Δ = (Q.slash {v}).Δ

variable {S S' : Patchwork (StepLabel Ω N) α β} {p : ℕ}

omit [Preorder Ω] in
theorem LiftPoint.turn (x : LiftPoint p K R J N S) (A : Motion Ω) (c : FixedOff J t) :
    LiftPoint p K (A.roll t R) J N ((A.plus (Tag Ω N)).roll t S) := by
  obtain ⟨v,d,h,r⟩ := x
  exact ⟨v,d,h.turn A (fun _ e => c _ (fun m => Set.disjoint_left.mp d m e)),r⟩

-- Adapted from GraphMinor/GM20/Section4d.lean (wellBehaved_oneSlash).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem LiftPoint.back (x : LiftPoint p K R J N S) (y : LiftPoint p K T J' N S')
    (h : Simulated S S') : Simulated R T := by
  obtain ⟨v,_,a,p₁,l,r,_⟩ := x
  obtain ⟨v',_,b,p₂,l',r',d⟩ := y
  obtain ⟨ηv,ηe,hη⟩ := h
  have hl : ∀ e ∈ S.G.edgeSet, _ := fun e he ↦ by
    have := hη.1.φ_le e he
    rw [a.tag,b.tag] at this
    exact stepLabel_le this
  have lt := hη.1.roots_length
  have mt := hη.1.roots_mem
  rw [r,r'] at lt mt
  obtain ⟨hL,hm⟩ := roots_transfer R.G.roots_nodup T.G.roots_nodup l l' p₁ p₂ lt mt
  refine simulated_of_vertexStep a.step b.step hη (fun e he ↦ (hl e he).1) ?_
    (fun e he ↦ (hl e he).2.1) hL hm ?_
  · intro e he
    exact (hl e (S.dom_subset (a.step.A_subset he))).2.2 he
  rintro e ⟨he, -⟩ δ hδ
  rw [d] at hδ
  obtain ⟨-, -, m⟩ := hδ
  rw [T.Δ_verts e (b.step.edgeSet_eq ▸ he)] at m
  exact m

#print axioms LiftPoint.back

end Marked

end Halls

end
end SCG.GMT
