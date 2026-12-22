import GM.Classes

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
variable {q : Prop}

/-- For q = True the external alphabet must be globally well quasi ordered.
When q = False this recovers the unrestricted completion estimate. -/
def Guarded (q : Prop) (b0 : Charge) (C : Family P (PartialPatchwork Ω α β)) : Prop :=
  ∀ {k} {Q : Frame k} (f : Base P Q) {Φ : Type} [Preorder Φ] (ι : Ω ↪o Φ)
    (Z : Family Q Φ), Paid b0 Z (· ≤ ·) → (q → WellQuasiOrderedLE Φ) →
    Paid b0 (complete (C.pull f) ι Z) Simulated

theorem Guarded.here (h : Guarded q b0 C) (ι : Ω ↪o Φ) (z : Paid b0 Z (· ≤ ·))
    (w : q → WellQuasiOrderedLE Φ) :
    Paid b0 (complete C ι Z) Simulated :=
  h (.same P) ι Z z w

theorem Guarded.pull (h : Guarded q b0 C) (f : Base P Q) : Guarded q b0 (C.pull f) := by
  intro _ _ g Φ _ ι Z z w
  exact h (f.thenBase g) ι Z z w

theorem Guarded.sub (h : Guarded q b0 C) (a : ∀ s x, C₁.on s x → C.on s x) :
    Guarded q b0 C₁ := by
  intro _ _ f Φ _ ι Z z w
  apply (h f ι Z z w).sub
  rintro s H ⟨u,X,v,w⟩
  exact ⟨u,X,a _ _ v,w⟩

theorem Guarded.union (h : Guarded q b0 C₁) (g : Guarded q b0 C₂) :
    Guarded q b0 (GMT.union C₁ C₂) := by
  intro _ _ f Φ _ ι Z z w
  refine fixed_union (h f ι Z z w) (g f ι Z z w) ?_
  rintro s H ⟨a,X,e,t⟩
  exact Or.imp (fun b => ⟨a,X,b,t⟩) (fun b => ⟨a,X,b,t⟩) e

theorem Guarded.total (h : Guarded q b0 C) (y : Paid b0 Y (· ≤ ·))
    (w : q → WellQuasiOrderedLE Ω) {H : I → Patchwork Ω α β}
    (usesH : ∀ s i, D.on s i → uses Y s (H i))
    (mem : ∀ s i, D.on s i → C.on s (toPartialPatchwork (H i))) : Paid b0 D (Grove.sim H) :=
  (h.here ((OrderIso.refl Ω).toOrderEmbedding) y w).rename (f := H)
    (fun s i d => ⟨usesH s i d,_,mem s i d,identity_completion _⟩) (fun _ _ _ _ _ e => e)


theorem Controlled.guard (h : Controlled b0 C) : Guarded q b0 C :=
  fun f _ _ ι Z z _ => h f ι Z z

theorem Guarded.free (h : Guarded False b0 C) : Controlled b0 C :=
  fun f _ _ ι Z z => h f ι Z z False.elim

def support {A : Type} (D : Family P A) : Set A := {x | ∃ s, D.on s x}

#print axioms Guarded.total

end
end SCG.GMT
