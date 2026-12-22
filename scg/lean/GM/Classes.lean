import GM.Linked
import SCGEncoding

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
/-- The label families are allowed to vary with the state. -/
def uses (Y : Family P Ω) (s : P.Pt) (H : Patchwork Ω α β) : Prop :=
  ∀ e ∈ H.G.edgeSet, Y.on s (H.φ e)

omit [Preorder Ω] in
theorem uses.grow {H : Patchwork Ω α β} (a : uses Y s H) (h : P.ext s s') :
    uses Y s' H := fun _ u => Y.grow h (a _ u)

omit [Preorder Ω] in
theorem uses.restrict {H : Patchwork Ω α β} (a : uses Y s H) {A : RootedHypergraph α β}
    (h : A.toHypergraph ≤ H.G.toHypergraph) : uses Y s (H.restrict A) :=
  fun _ u => a _ (h.edgeSet_subset u)

def complete (C : Family P (PartialPatchwork Ω α β)) (ι : Ω ↪o Φ) (Z : Family P Φ) :
    Family P (Patchwork Φ α β) where
  on s H := uses Z s H ∧ ∃ X, C.on s X ∧ IsCompletion ι X H
  grow := by
    rintro s t H h ⟨a,X,b,c⟩
    exact ⟨a.grow h,X,C.grow h b,c⟩

/-- Uniform quantitative version of the extension by new labels in
Graph Minors XVIII, Section 6. Already assigned labels have to agree
with the embedding. All labels used come from one controlled family. -/
def Controlled (b0 : Charge) (C : Family P (PartialPatchwork Ω α β)) : Prop :=
  ∀ {k} {Q : Frame k} (f : Base P Q) {Φ : Type} [Preorder Φ] (ι : Ω ↪o Φ)
    (Z : Family Q Φ), Paid b0 Z (· ≤ ·) → Paid b0 (complete (C.pull f) ι Z) Simulated

theorem Controlled.here (h : Controlled b0 C) (ι : Ω ↪o Φ) (z : Paid b0 Z (· ≤ ·)) :
    Paid b0 (complete C ι Z) Simulated :=
  h (.same P) ι Z z

theorem Controlled.pull (h : Controlled b0 C) (f : Base P Q) : Controlled b0 (C.pull f) := by
  intro _ _ g Φ _ ι Z z
  exact h (f.thenBase g) ι Z z

theorem Controlled.sub (h : Controlled b0 C) (a : ∀ s x, C₁.on s x → C.on s x) :
    Controlled b0 C₁ := by
  intro _ _ f Φ _ ι Z z
  apply (h f ι Z z).sub
  rintro s H ⟨u,X,v,w⟩
  exact ⟨u,X,a _ _ v,w⟩

def alt (Y : Family P Ω) (Z : Family P Φ) : Family P (DisjointUnionQuasiOrder Ω Φ) :=
  Y.sum Z

theorem alt_fixed (h : Paid b0 Y (· ≤ ·)) (g : Paid b0 Z (· ≤ ·)) : Paid b0 (alt Y Z) (· ≤ ·) := by
  refine (h.sum g).rename (f := id) (fun _ _ a => a) ?_
  intro s x y _ _ e
  cases e with
  | left u => exact DisjointUnionLE.inl u
  | right u => exact DisjointUnionLE.inr u

theorem fixed_union {A : Type} {R : A → A → Prop} {U V W : Family P A}
    (u : Paid b0 U R) (v : Paid b0 V R) (d : ∀ s x, W.on s x → U.on s x ∨ V.on s x) : Paid b0 W R := by
  refine (u.sum v).represent (fun (x : A) b => b = Sum.inl x ∨ b = Sum.inr x) ?_ ?_
  · intro s x a
    rcases d s x a with h|h
    · exact ⟨.inl x,h,Or.inl rfl⟩
    exact ⟨.inr x,h,Or.inr rfl⟩
  rintro x y b c (rfl|rfl) (rfl|rfl) e <;> cases e <;> assumption

def union (C₁ C₂ : Family P (PartialPatchwork Ω α β)) :
    Family P (PartialPatchwork Ω α β) where
  on s H := C₁.on s H ∨ C₂.on s H
  grow h e := e.imp (C₁.grow h) (C₂.grow h)

theorem Controlled.union (h : Controlled b0 C₁) (g : Controlled b0 C₂) :
    Controlled b0 (GMT.union C₁ C₂) := by
  intro _ _ f Φ _ ι Z z
  refine fixed_union (h f ι Z z) (g f ι Z z) ?_
  rintro s H ⟨a,X,e,t⟩
  exact Or.imp (fun b => ⟨a,X,b,t⟩) (fun b => ⟨a,X,b,t⟩) e

def congruent (C : Family P (PartialPatchwork Ω α β)) :
    Family P (PartialPatchwork Ω α β) where
  on s := (· ∈ equivClosure {x | C.on s x})
  grow := by
    rintro s t x h ⟨y,b,e⟩
    exact ⟨y,C.grow h b,e⟩

theorem Controlled.congruent (h : Controlled b0 C) : Controlled b0 (GMT.congruent C) := by
  intro _ _ f Φ _ ι Z z
  apply (h f ι Z z).sub
  rintro s H ⟨a,X,⟨Y,b,e⟩,t⟩
  exact ⟨a,Y,b,t.congr_left e⟩

theorem identity_completion (H : Patchwork Ω α β) :
    IsCompletion ((OrderIso.refl Ω).toOrderEmbedding) (toPartialPatchwork H) H := by
  refine ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro e _ ω h
  exact WithBot.coe_inj.mp h

theorem Controlled.total (h : Controlled b0 C) (y : Paid b0 Y (· ≤ ·)) {H : I → Patchwork Ω α β}
    (usesH : ∀ s i, D.on s i → uses Y s (H i))
    (mem : ∀ s i, D.on s i → C.on s (toPartialPatchwork (H i))) : Paid b0 D (Grove.sim H) :=
  (h.here ((OrderIso.refl Ω).toOrderEmbedding) y).rename (f := H)
    (fun s i d => ⟨usesH s i d,_,mem s i d,identity_completion _⟩) (fun _ _ _ _ _ e => e)

#print axioms Controlled.union
#print axioms Controlled.total

end
end SCG.GMT
