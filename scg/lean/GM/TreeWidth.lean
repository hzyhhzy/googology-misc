import GM.BoundedTree
import GraphMinor.GM18.Section6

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
variable [Infinite β] {H : I → Patchwork Ω α β} {n : ℕ}

/-- Quantitative GM IV (9.1). No global WQO assumption on the label type. -/
theorem treeWidth (a : Paid b0 Y (· ≤ ·))
    (u : ∀ s i, D.on s i → uses Y s (H i))
    (b : ∀ i, (H i).IsRobust)
    (w : ∀ i, TreeWidthLE (H i).G n) :
    Paid b0 D (Grove.sim H) := by
  choose T τ d g using fun i => Grove.link_width (H i) (b i) (w i)
  exact Grove.bounded_width (ι := fun _ => ℕ) a u (fun i => (b i).isRemovable) d g

theorem treeWidthOn (a : Paid b0 Y (· ≤ ·))
    (u : ∀ s i, D.on s i → uses Y s (H i))
    (b : ∀ s i, D.on s i → (H i).IsRobust)
    (w : ∀ s i, D.on s i → TreeWidthLE (H i).G n) :
    Paid b0 D (Grove.sim H) := by
  let q := fun i => (H i).IsRobust ∧ TreeWidthLE (H i).G n
  have l := treeWidth (D := D.cut q) (H := fun x => H x.val) (n := n) a
    (fun s x => u s x.val) (fun x => x.property.1) (fun x => x.property.2)
  exact l.represent (fun i x => x.val = i)
    (fun s i d => ⟨⟨i,b _ _ d,w _ _ d⟩,d,rfl⟩) (by rintro _ _ _ _ rfl rfl h; exact h)

def narrow (P : Frame j) (n : ℕ) : Family P (PartialPatchwork Ω α β) where
  on _ X := X ∈ robustBoundedTWClass Ω α β n
  grow _ h := h

/-- Quantitative GM XVIII (6.2), including arbitrary completion of
partial labels. -/
theorem controlled_width (P : Frame j) (n : ℕ) :
    Controlled b0 (narrow (Ω := Ω) (α := α) (β := β) P n) := by
  intro _ _ _ Φ _ ι Z z
  refine treeWidthOn (H := id) (n := n) z (fun _ _ h => h.1) ?_ ?_
  · rintro s G ⟨_,X,⟨r,_⟩,h⟩ e he
    change e ∈ G.G.edgeSet at he
    rw [h.G_eq] at he
    change (G.Δ e).IsRobust
    rw [h.Δ_eq he]
    exact r e he
  rintro s G ⟨_,X,⟨_,w⟩,h⟩
  change TreeWidthLE G.G n
  rw [h.G_eq]
  exact treeWidthLE_of_hasPatchworkTreeWidthLE w

#print axioms treeWidth
#print axioms controlled_width

end
end SCG.GMT
