import GM.MarkedTangles
import GM.MarkedSurface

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

theorem Rated.empty : Rated (∅ : Set (Form α β)) := by
  constructor
  · intro _ _ _ _ h
    obtain ⟨_,⟨_,m,_⟩,_⟩ := h 0
    exact m.elim
  intro _ _ _ _ _ _ _ _ _ _ _ a _ _ _ h
  exact Paid.vacuous a.paid.vis _ (by intro s i m; obtain ⟨_,e,_⟩ := h s i m; exact e.elim)

theorem types {𝒮 : Set GradedSurface} (f : 𝒮.Finite) (K : ℕ) :
    Rated (⋃ X ∈ 𝒮, SurfaceSet (α := α) (β := β) X K) := by
  induction 𝒮, f using Set.Finite.induction_on with
  | empty => simpa using (Rated.empty (α := α) (β := β))
  | @insert a U _ _ ih =>
    rw [Set.biUnion_insert]
    exact Rated.unite (on_surface _ _) ih

#print axioms types

end Marked

end Halls

end
end SCG.GMT
