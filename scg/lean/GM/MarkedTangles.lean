import GM.MarkedPlace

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

/-- Quantitative transfer from the hearts of the linked locations. The marked
singleton labels have a meter at Ω₃, even though the completion labels for
all other pieces may be much more expensive. -/
theorem Rated.linked [Infinite β] [WellQuasiOrderedLE Ω] (p : Rated 𝓕)
    (l : 1 ≤ θ) (a : Offer A Y U)
    (u : ∀ s i, D.on s i → uses Y s (G i))
    (g : ∀ s i, D.on s i → IsFree (G i))
    (r : ∀ s i, D.on s i → IsRootless (G i))
    (f : ∀ s i, D.on s i → (G i).dom = (G i).G.edgeSet)
    (e : ∀ s i, D.on s i → (G i).G.edgeSet.Nonempty)
    (v : ∀ s i, D.on s i → ∀ x ∈ (G i).G.vertexSet, ∃ y, (G i).G.Inc y x)
    (d : ∀ s i, D.on s i → ∃ Hot, Sparse (G i).G Hot ∧
      (∀ e ∈ Hot, U.on s ((G i).φ e)) ∧ Covers 𝓕 θ ((G i).relabel fun _ => ()) Hot) :
    Paid highCharge D (A.sim G) := by
  have rb : ∀ s i, D.on s i → (G i).IsRobust := by
    intro s i m e h
    refine Patch.IsFree.isRobust ?_ (g s i m e h)
    rw [(G i).Δ_verts e h]
    exact (G i).G.vertexSet_finite.subset fun _ a => (G i).G.vertex_mem_of_inc a
  obtain ⟨𝓢,z,o⟩ := isolate p l
  refine Motion.tangles (l.trans (Nat.le_self_pow two_ne_zero _)) (z.tracked_price a)
    a.compat inferInstance z.tracked_static a.paid u r rb ?_
  intro s i m
  obtain ⟨Hot,j,b,c⟩ := d s i m
  have h := o _ Hot (fun e => g s i m e) (r s i m) (rb s i m).isRemovable
    (e s i m) j (v s i m) c
  exact h.isolated b (f s i m) (g s i m)

#print axioms Rated.linked

end Marked

end Halls

end
end SCG.GMT
