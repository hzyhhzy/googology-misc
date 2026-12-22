import GM.Reorder
import GM.Guarded
import GM.Total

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

def sim (A : Motion Ω) (H : I → Patchwork Ω α β) (i k : I) := A.flex (H i) (H k)

/-- The outer labels can be extended by any new ordered family.
The action on this extension only has to agree on the old alphabet. -/
def Price (A : Motion Ω) (b0 : Charge) (C : Family P (PartialPatchwork Ω α β)) : Prop :=
  ∀ {k} {V : Frame k} (f : Base P V) {Φ : Type} [Preorder Φ] (ι : Ω ↪o Φ)
    (Z : Family V Φ), Paid b0 Z (· ≤ ·) → WellQuasiOrderedLE Φ →
    ∀ (B : Motion Φ), B.Compatible (· ≤ ·) → A.Extends B ι →
    Paid b0 (complete (C.pull f) ι Z) B.flex

theorem Price.of_guard (A : Motion Ω) (h : Guarded True b0 C) : A.Price b0 C := by
  intro _ _ f Φ _ ι Z z w B _ _
  exact (h f ι Z z (fun _ => w)).rename (f := id) (fun _ _ p => p)
    (fun _ _ _ _ _ t => B.of_sim t)

theorem Price.pull (h : A.Price b0 C) (f : Base P Q) : A.Price b0 (C.pull f) :=
  by
    intro _ _ g Φ _ ι Z z w
    exact h (f.thenBase g) ι Z z w

theorem Price.sub (h : A.Price b0 C) (e : ∀ s X, C₁.on s X → C.on s X) :
    A.Price b0 C₁ := by
  intro _ _ f Φ _ ι Z z w B a b
  apply (h f ι Z z w B a b).sub
  rintro _ _ ⟨u,X,v,g⟩
  exact ⟨u,X,e _ _ v,g⟩

theorem Price.union (h : A.Price b0 C₁) (g : A.Price b0 C₂) :
    A.Price b0 (GMT.union C₁ C₂) := by
  intro _ _ f Φ _ ι Z z w B a b
  refine fixed_union (h f ι Z z w B a b) (g f ι Z z w B a b) ?_
  rintro _ _ ⟨u,X,e,t⟩
  exact Or.imp (fun v => ⟨u,X,v,t⟩) (fun v => ⟨u,X,v,t⟩) e

theorem Price.congruent (h : A.Price b0 C) : A.Price b0 (GMT.congruent C) := by
  intro _ _ f Φ _ ι Z z w B a b
  apply (h f ι Z z w B a b).sub
  rintro _ _ ⟨u,X,⟨Y,v,e⟩,t⟩
  exact ⟨u,Y,v,t.congr_left e⟩

theorem Price.total (h : A.Price b0 C) (v : A.Compatible (· ≤ ·))
    (y : Paid b0 Y (· ≤ ·)) (w : WellQuasiOrderedLE Ω) {H : I → Patchwork Ω α β}
    (u : ∀ s i, D.on s i → uses Y s (H i))
    (m : ∀ s i, D.on s i → C.on s (toPartialPatchwork (H i))) : Paid b0 D (A.sim H) :=
  (h (Base.same P) ((OrderIso.refl Ω).toOrderEmbedding) Y y w A v
    (Extends.id A)).rename (f := H) (fun s i d => ⟨u s i d,_,m s i d,identity_completion _⟩)
    (fun _ _ _ _ _ e => e)

variable {U V : Patchwork Φ α β}

theorem complete_roll (h : A.Extends B ι) (c : IsCompletion ι (toPartialPatchwork R) U) :
    IsCompletion ι (toPartialPatchwork (A.roll t R)) (B.roll t U) := by
  refine ⟨c.G_eq,c.dom_eq,?_,c.Δ_eq,?_⟩
  · intro e d
    have k : U.φ e = ι (R.φ e) := c.φ_eq (R.dom_subset d) rfl
    change B.word _ _ _ = A.word _ _ _
    rw [k,h.word,c.μ_eq d]
    rfl
  intro e u x k
  obtain rfl : A.act (t e) (R.φ e) = x := WithBot.coe_inj.mp k
  rw [φ,c.φ_eq u (show (toPartialPatchwork R).φ e = ↑(R.φ e) from rfl),(h _).2]

theorem Price.totals {H : I → Patchwork Ω α β} (h : Paid b0 D (A.sim H)) :
    A.Price b0 (GMT.totals D H) := by
  intro _ _ f Φ _ ι Z _ _ B _ b
  apply (h.pull f).represent (fun X i => IsCompletion ι (toPartialPatchwork (H i)) X)
  · rintro s X ⟨_,_,⟨i,v,rfl⟩,u⟩
    exact ⟨i,v,u⟩
  rintro _ _ _ _ a c ⟨t,e⟩
  exact ⟨t,transfer (complete_roll b a) c e⟩

#print axioms Price.totals

end Motion

end
end SCG.GMT
