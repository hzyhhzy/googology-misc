import GM.CubicPatch
import SCGFourBound
import GM.Tangles

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open GraphMinor.GM18

theorem ink_bound (h : Fixed Y CutNode.rel) : Fixed (Ink.available Y) (· ≤ ·) := by
  let f : Ink p → Unit ⊕ CutNode p
    | .root => .inl ()
    | .marked v => .inr v
  have u := Fixed.finite (allOf P Unit) Eq (fun _ => rfl)
  refine (u.sum h).rename (f := f) ?_ ?_
  · rintro _ (_|_) v <;> exact v
  rintro s (_|a) (_|b) _ _ h <;> simp only [f] at h <;> cases h
  · trivial
  assumption

theorem patch_robust (x : LargeCore p) : (patch x).IsRobust := by
  intro e h
  apply Patch.IsFree.isRobust _ ((plate x).free e h)
  rw [(patch x).Δ_verts _ h]
  exact (patch x).G.vertexSet_finite.subset (fun _ a => (patch x).G.vertex_mem_of_inc a)

def initial (x : LargeCore p) := patch x.original.adjust

theorem initial_uses (a : (active Y).on s x) : uses (Ink.available Y) s (initial x) :=
  fun e _ => told (x.original.active_adjust a) e

def flat (Y : Family P (CutNode p)) (n : ℕ) :=
  (active Y).subset (fun x => TreeWidthLE (initial x).G n)

/-- Every fixed tree-width in the line patchwork already fits in the
strict upper cut, including the actual labels from the SCG decomposition. -/
theorem flat_bound (h : Fixed Y CutNode.rel) (n : ℕ) : Fixed (flat Y n) embeds := by
  have a := treeWidthOn (D := flat Y n) (H := initial) (n := n) (high_iff.mpr (ink_bound h))
    (fun _ _ c => initial_uses c.1) (fun _ x _ => patch_robust x.original.adjust)
    (fun _ _ c => c.2)
  exact (high_iff.mp a).rename (f := id) (fun _ _ d => d)
    (fun _ x y _ _ g => ⟨x.original,y.original,g⟩)

/-- Local classes may depend on the forbidden clique and the input frame.
No dependence on the size of the graph or on one particular tangle. -/
def IsolatingBound (p : ℕ) :=
  ∀ ⦃j⦄, j ≤ 3 → ∀ ⦃P : Frame j⦄ (Y : Family P (CutNode p)), Light Y CutNode.rel →
    ∃ (θ : ℕ) (C : Family P (PartialPatchwork (Ink p) ℕ (Option ℕ))),
      1 ≤ θ ∧ Controlled highCharge C ∧ ∀ s x, (active Y).on s x → isolated C θ s (initial x)

theorem isolating_patches (h : IsolatingBound p) : BoundInput p := by
  intro j d P Y y
  obtain ⟨θ,C,l,hc,u⟩ := h d Y y
  have a := tangleBound (D := active Y) (H := initial) l hc (high_iff.mpr (ink_bound y.fixed))
    (fun _ _ g => initial_uses g) (fun _ _ _ => by
      ext v
      change v ∈ ([] : List ℕ) ↔ v ∈ (∅ : Set ℕ)
      simp)
    (fun _ x _ => patch_robust x.original.adjust) u
  exact (high_iff.mp a).rename (f := id) (fun _ _ d => d)
    (fun _ x y _ _ g => ⟨x.original,y.original,g⟩)

theorem exact_of_isolation (h : ∀ p, 5 ≤ p → IsolatingBound p) : Exact :=
  of_cores_above_four (fun p l => toCore (isolating_patches (h p l)))

#print axioms flat_bound
#print axioms exact_of_isolation

end
end SCG.GMT
