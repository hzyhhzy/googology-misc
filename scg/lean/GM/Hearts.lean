import GM.Places

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

def Incident (x : ColouredPainting χ) : Prop :=
  ∀ v ∈ x.Γ.V, ∃ c ∈ x.Γ.E, v ∈ tilde c

def hearts (hd : χ.IsDisjoint) (L : Family P (Place χ)) (θ : ℕ) :
    Family P (GM18.PartialPatchwork (ColourScheme.Colour hd) S (Set S)) where
  on s H := H ∈ heartClass hd {x | L.on s x ∧ Incident x.P} θ
  grow := by
    rintro _ _ _ a ⟨x,⟨b,c⟩,d,g⟩
    exact ⟨x,⟨L.grow a b,c⟩,d,g⟩

theorem wb_hearts (hd : χ.IsDisjoint) (h : IsWellBehavedPlaces (support L)) (θ : ℕ) :
    GM18.WellBehaved (support (hearts hd L θ)) := by
  apply (wellBehaved_heartClass hd θ (Pl := {x | x ∈ support L ∧ Incident x.P})
    (h.mono (Pl' := {x | x ∈ support L ∧ Incident x.P}) (fun _ a => a.1)) (fun _ a => a.2)).mono
  rintro H ⟨s,x,⟨b,c⟩,d,g⟩
  exact ⟨x,⟨⟨s,b⟩,c⟩,d,g⟩

variable {Φ : Type} [Preorder Φ] {hd : χ.IsDisjoint}
  {ι : ColourScheme.Colour hd ↪o Φ}

def Tags (ι : ColourScheme.Colour hd ↪o Φ) (H : Patchwork Φ S (Set S))
    (x : Labelled χ (Φ × Mark)) : Prop :=
  Incident x.place.P ∧ ∃ e, IsCompletedHeart hd x.place ι e H ∧
    ∀ A, x.label A = (H.φ (e A.toRootedHypergraph),
      marchPattern A.π (H.Δ (e A.toRootedHypergraph)))

-- Adapted from GraphMinor/GM19/Section9d.lean (wellBehaved_heartClass).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem of_tags {H G : Patchwork Φ S (Set S)} {x y : Labelled χ (Φ × Mark)}
    (u : Tags ι H x) (v : Tags ι G y) (h : outline (taggedOrder Φ θ) x y) :
    Simulated H G := by
  obtain ⟨a,e,b,c⟩ := u
  obtain ⟨_,e',b',c'⟩ := v
  obtain ⟨τ,t,l⟩ := h
  apply simulated_of_outline hd t b b' a
  · intro A m
    have q := l A m
    rw [c,c'] at q
    exact q.1
  intro A m
  have q := l A m
  rw [c,c'] at q
  obtain ⟨g,_,_,_,_,_,d,_⟩ := t
  refine mapsTo_of_pattern A.π_nodup (τ A).π_nodup (d A m).1.symm ?_ ?_ q.2
  · rw [b.Δ_new _ ⟨A,m,rfl⟩]
    rfl
  rw [b'.Δ_new _ ⟨τ A,g A m,rfl⟩]
  rfl

theorem price_hearts (hd : χ.IsDisjoint) (h : Priced b0 L) (θ : ℕ) :
    Guarded True b0 (hearts hd L θ) := by
  intro _ Q f Φ _ ι Z z w
  have : WellQuasiOrderedLE Φ := w trivial
  refine (h f _ _ (tag_arm z θ)).represent (Tags ι) ?_ (fun _ _ _ _ a b u => of_tags a b u)
  rintro s H ⟨a,X,⟨x,⟨m,v⟩,d,e,u⟩,c⟩
  have k := isCompletedHeart_of hd u c
  let t := fun A : Arm x.P.Γ =>
    (H.φ (e A.toRootedHypergraph),marchPattern A.π (H.Δ (e A.toRootedHypergraph)))
  refine ⟨⟨x,t⟩,⟨m,?_⟩,v,e,k,fun _ => rfl⟩
  intro A g
  have l : A.π.length < θ := by
    rw [← A.order_eq]
    exact (x.L.order_le g).trans_lt d
  refine ⟨a (e A.toRootedHypergraph) ?_,marchPattern_mem l _⟩
  rw [k.E_eq]
  exact Or.inr ⟨_,⟨A,g,rfl⟩,rfl⟩

#print axioms wb_hearts
#print axioms price_hearts

end Paint

end
end SCG.GMT
