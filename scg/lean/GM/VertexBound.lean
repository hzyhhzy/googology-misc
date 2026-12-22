import GM.VertexEmbedding

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
namespace SmallBag
variable {α β Ω : Type} {j m n : ℕ} {P : Frame j} {Y : Family P Ω}
  {G H : Patchwork Ω α β} {c : Fin m ≃ G.G.vertexSet} {d : Fin m ≃ H.G.vertexSet}
  {e e' : β}
variable [Preorder Ω]

def byCount (Y : Family P Ω) (p : ℕ → Prop) : Family P (Patchwork Ω α β) where
  on s H := p H.G.vertexSet.ncard ∧ H.IsRemovable ∧ uses Y s H
  grow h a := ⟨a.1,a.2.1,a.2.2.grow h⟩

theorem exact_count (y : Paid b0 Y (· ≤ ·)) (m : ℕ) :
    Paid b0 (byCount (α := α) (β := β) Y (· = m)) Simulated := by
  let A := {G : Patchwork Ω α β // G.G.vertexSet.ncard = m}
  let C : ∀ x : A, Fin m ≃ x.val.G.vertexSet :=
    fun x => coordEquiv x.val.G.vertexSet_finite x.property
  let E (x : A) := x.val.G.edgeSet
  let : ∀ x, Fintype (E x) := fun x => x.val.G.edgeSet_finite.fintype
  let label (x : A) (e : E x) := (tag (G := x.val) (C x) e.val,x.val.φ e.val)
  have t := (Paid.finite y.vis (allOf P (TypeTag m)) Eq (fun _ => rfl)).product y
  let code (x : A) := (root x.val (C x),pack (label x))
  have r := (Paid.finite y.vis (allOf P (MarchIn m)) Eq (fun _ => rfl)).product t.words
  refine r.represent (fun G w => ∃ x : A, x.val = G ∧ G.IsRemovable ∧ code x = w) ?_ ?_
  · rintro s H ⟨p,b,u⟩
    let x : A := ⟨H,p⟩
    refine ⟨code x,⟨trivial,?_⟩,x,rfl,b,rfl⟩
    intro v hv
    obtain ⟨e,rfl⟩ := pack_mem (h := label x) hv
    exact ⟨trivial,u e.val e.property⟩
  rintro _ _ _ _ ⟨x,rfl,_,rfl⟩ ⟨z,rfl,b,rfl⟩ h
  obtain ⟨f,inj,g⟩ := pack_match (h := label x) (k := label z) h.2
  exact match_edges (c := C x) (d := C z) h.1 b f inj g

theorem bounded_count (y : Paid b0 Y (· ≤ ·)) (n : ℕ) :
    Paid b0 (byCount (α := α) (β := β) Y (· ≤ n)) Simulated := by
  induction n with
  | zero =>
    exact (exact_count (α := α) (β := β) y 0).sub
      (fun _ _ h => ⟨Nat.eq_zero_of_le_zero h.1,h.2⟩)
  | succ n ih =>
    refine fixed_union ih (exact_count y (n+1)) ?_
    intro _ _ h
    exact h.1.eq_or_lt.elim (fun a => Or.inr ⟨a,h.2⟩)
      (fun a => Or.inl ⟨Nat.le_of_lt_succ a,h.2⟩)

def small (P : Frame j) (n : ℕ) : Family P (PartialPatchwork Ω α β) where
  on _ H := H.G.vertexSet.ncard ≤ n ∧ H.IsRemovable
  grow _ h := h

theorem controlled (P : Frame j) (n : ℕ) :
    Controlled b0 (small (Ω := Ω) (α := α) (β := β) P n) := by
  intro _ _ _ Φ _ ι Z z
  apply (bounded_count (α := α) (β := β) z n).sub
  rintro s H ⟨u,X,⟨k,b⟩,a⟩
  refine ⟨a.G_eq.symm ▸ k,?_,u⟩
  intro e he
  rw [a.G_eq] at he
  unfold Patchwork.IsRemovableEdge
  rw [a.G_eq,a.Δ_eq he]
  exact b e he

#print axioms bounded_count
#print axioms controlled

end SmallBag

end
end SCG.GMT
