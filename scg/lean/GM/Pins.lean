import GM.DirectedProof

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

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}


namespace Pins
variable {N : ℕ} {q : α ⊕ α} {v : List (α ⊕ α)} {e : Set S}
  {z : ColouredPainting χ'} {q' : β ⊕ β} {u : List (β ⊕ β)}

/-- An individual internal edge has the required arity as well as the colour. -/
def matchAt (χ : ColourScheme S α) (q : α ⊕ α) (k : ℕ) (c : α) : Prop :=
  match q with
  | .inl a => k = 2 ∧ χ.Ω2.le a c
  | .inr a => k = 3 ∧ χ.Ω3.le a c

def has (x : ColouredPainting χ) (q : α ⊕ α) (e : Set S) :=
  e ∈ x.Γ.E ∧ Painting.IsInternal e ∧ matchAt χ q (tilde e).ncard (x.φ e)

def Few (N : ℕ) (q : α ⊕ α) (x : ColouredPainting χ) :=
  ∀ f : Fin N → Set S, Function.Injective f → (∀ i, has x q (f i)) → False

def Scarce (A : Set (ColouredPainting χ)) (N : ℕ) (v : List (α ⊕ α)) :=
  ∀ x ∈ A, ∀ q ∈ v, Few N q x

def Allowed (χ : ColourScheme S α) (v : List (α ⊕ α)) :=
  ∀ q ∈ v, Rim.legal χ q

theorem Few.transport (w : Few N q x) (h : Set S → Set S')
    (a : ∀ e, has z q' e → ∃ c, has x q c ∧ h c = e) :
    Few N q' z := by
  intro f l t
  choose g b e using fun i => a (f i) (t i)
  exact w g (fun i j m => l ((e i).symm.trans ((congrArg h m).trans (e j)))) b

theorem Few.image {g : S ≃ₜ S} [T2Space S] (w : Few N q x) (h : IsColouredImage g x y) :
    Few N q y := by
  refine w.transport (Set.image g) ?_
  rintro f ⟨i,u,a⟩
  rw [h.E_eq] at i
  obtain ⟨e,m,rfl⟩ := i
  rw [h.φ e m,ncard_tilde_image] at a
  exact ⟨e,⟨m,isInternal_iff_not_border.mpr fun v => isInternal_iff_not_border.mp u
    ((isBorder_image g).mpr v),a⟩,rfl⟩

theorem Scarce.close [T2Space S] (w : Scarce A N v) : Scarce (classOf A) N v := by
  rintro _ ⟨x,i,g,_,h⟩ q k
  exact (w _ i _ k).image h

variable {Γ : GM19.Painting S} {K : GM19.Drawing S} {ψ : S' → S}
  [T2Space S] [T2Space S'] [Nonempty S']
  {a₀ : α} {D₀ : FrameData χ.Φ Γ K ψ} {hF : IsFeature χ.Φ K} {flip : Set S' → Bool}

theorem Few.cut (w : Few N q x) (d : FrameData χ.Φ x.Γ K ψ) (t : IsAnchored x.Γ K) :
    Few N q (fragPainting (a₀ := a₀) D₀ hF flip x d t) := by
  refine w.transport (Set.preimage ψ) ?_
  rintro b ⟨i,h,m⟩
  obtain ⟨e,g,l,n,rfl⟩ := d.exists_lift_of_internal flip i h
  have y := d.pull.subset_R g l n
  have r : ψ '' (ψ ⁻¹' e) = e := image_preimage_eq_of_subset (y.trans (image_subset_range _ _))
  have u : matchAt χ q (tilde (ψ ⁻¹' e)).ncard (fragφ x ψ a₀ (ψ ⁻¹' e)) := by cases q <;> exact m
  rw [fragφ_eq (r.symm ▸ g),r,d.pull.ncard_tilde g y] at u
  exact ⟨e,⟨g,isInternal_iff_not_border.mpr l,u⟩,rfl⟩

theorem Scarce.cut (w : Scarce A N v)
    (seq : I → ColouredPainting χ) (u : ∀ i, seq i ∈ A)
    (D : ∀ i, FrameData χ.Φ (seq i).Γ K ψ) (H : ∀ i, IsAnchored (seq i).Γ K) :
    Scarce (Set.range fun i => fragPainting (a₀ := a₀) D₀ hF flip (seq i) (D i) (H i)) N v := by
  rintro _ ⟨i,rfl⟩ q k
  exact (w (seq i) (u i) q k).cut (D i) (H i)

#print axioms Few.cut
#print axioms Scarce.close

end Pins

end Paint

end
end SCG.GMT
