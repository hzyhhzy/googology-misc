import GM.OrbitDecompose
import GM.Tangles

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
namespace Motion
variable {A : Motion Ω} {B : Motion Φ} {R S T : Patchwork Ω α β} {t u : β → Spin}

variable {θ : ℕ} {H : I → Patchwork Ω α β} [Infinite β] {M : Motion Ω}

theorem Price.broad (c : M.Price b0 C) (θ : ℕ) :
    M.Price b0 (GMT.broaden C θ) :=
  Price.enlarge (Price.sub (C₁ := limited C θ) c (fun _ _ a => a.1))
    (Price.of_guard _ (Controlled.guard (controlled_width P (3*θ+1))))
    ((theorem_6_2_proof (3*θ+1)).mono (by rintro _ ⟨_,g⟩; exact g))

theorem tangles (h : 1 ≤ θ) (c : M.Price b0 C) (aM : M.Compatible (· ≤ ·))
    (wΩ : WellQuasiOrderedLE Ω) (wC : WellBehaved (support C))
    (y : Paid b0 Y (· ≤ ·))
    (u : ∀ s i, D.on s i → uses Y s (H i))
    (r : ∀ s i, D.on s i → IsRootless (H i)) (b : ∀ s i, D.on s i → (H i).IsRobust)
    (e : ∀ s i, D.on s i → isolated C θ s (H i)) : Paid b0 D (M.sim H) := by
  let A := plans D H (broaden C θ)
  let q := fun t => ∃ s, A.on s t
  let J := Subtype q
  let F := fun x : J => H x.val.key
  have a : Paid b0 (A.cut q) (M.sim F) :=
    Grove.Orbit.rotundBound (ι := fun x : J => Fin x.val.n)
      (S := fun x => x.val.S) (σ := fun x => x.val.σ) (H := F)
      (fun x => x.property) y (fun s x g => u s _ g.1)
      (Price.broad c θ) aM wΩ (wb_broaden wC θ) broad_roots
      (fun x => r _ _ x.property.choose_spec.1) (fun x => b _ _ x.property.choose_spec.1)
      (fun x => x.val.td) (fun x => x.val.rot) (fun x => x.val.proper) (fun _ _ g => g.2)
  refine Paid.casesOf (fun i => large θ (H i)) ?_ ?_
  · refine a.represent (fun i x => x.val.key = i.val) ?_ ?_
    · intro s i v
      obtain ⟨t,p,m⟩ := choose_tree h i.val (D := D) v (r s _ v) (b s _ v) i.property (e s _ v)
      exact ⟨⟨t,s,p⟩,p,m⟩
    intro i l x z g t d
    change M.flex (H x.val.key) (H z.val.key) at d
    rw [g,t] at d
    exact d
  have l := treeWidthOn (D := D.cut (fun i => ¬large θ (H i))) (H := fun i => H i.val) (n := 3*θ+1) y
    (fun s i => u s i.val) (fun s i => b s i.val)
    (fun s i v => width_of_small i.property h (r s _ v))
  exact l.rename (f := id) (fun _ _ v => v) (fun _ _ _ _ _ e => M.of_sim e)

#print axioms tangles

end Motion

end
end SCG.GMT
