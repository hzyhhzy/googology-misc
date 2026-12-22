import GM.Normalize
import GM.Slice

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

variable {T : Palette P χ} {m : Account T d} {f : Base P Q}
  {A : Set (ColouredPainting χ)} [T2Space S]
  {K H U : GM19.Drawing S} {g : S ≃ₜ S} {n : ℕ}

variable [Nonempty α] {Y : I → Type} [∀ t, TopologicalSpace (Y t)]
  [∀ t, T2Space (Y t)] [∀ t, Nonempty (Y t)] {ψ : ∀ t, Y t → S}

namespace Slice

def within (K : GM19.Drawing S) (A : Set (ColouredPainting χ)) :=
  {x : ColouredPainting χ // x ∈ A ∧ hits K x}

def handle (K : GM19.Drawing S) (x : ColouredPainting χ) : {R : Set S | R ⊆ K.V} :=
  ⟨K.V ∩ x.Γ.V,inter_subset_left⟩

theorem glue [Finite I] (v : Visible b0 P) (F : IsFeature χ.Φ K)
    (cover : IsCover K ψ)
    (D : ∀ t, ∀ x : within K A, FrameData χ.Φ x.val.Γ K (ψ t))
    (a : ∀ x : within K A, IsAnchored x.val.Γ K)
    (h : ∀ (t : I) (p : within K A) (flip : Set (Y t) → Bool) (a₀ : α),
      ∃ B : Set (ColouredPainting (fragScheme χ a₀ (D t p) F flip)),
        (∀ x : within K A, fragPainting (D t p) F flip x.val (D t x) (a x) ∈ B) ∧
        Paid b0 ((palette T a₀ (D t p) F flip).accepted B) linear) :
    Paid b0 ((T.accepted A).subset (hits K)) linear := by
  by_cases r : Nonempty (within K A)
  case neg =>
    exact Paid.vacuous v _ (fun _ x u => r ⟨x,u.1.1,u.2⟩)
  obtain ⟨p⟩ := r
  let a₀ : α := Classical.arbitrary α
  have w := fun t => (D t p).exists_flip
  choose flip z using w
  choose B memB pay using fun t => h t p (flip t) a₀
  let L t := palette T a₀ (D t p) F (flip t)
  let C t := ColouredPainting (fragScheme χ a₀ (D t p) F (flip t))
  let U : ∀ t, Family P (C t) := fun t => (L t).accepted (B t)
  have b := Paid.pi (U := U) (T := fun _ => linear) v pay
  let M := {R : Set S | R ⊆ K.V}
  have : Finite M := K.finite_V.finite_subsets.to_subtype
  have c := Paid.finite v (allOf P M) Eq (fun _ => rfl)
  let leg (x : within K A) (t : I) : C t :=
    fragPainting (D t p) F (flip t) x.val (D t x) (a x)
  refine Paid.fromCut (fun x => x ∈ A ∧ hits K x) ?_ (fun _ _ e => ⟨e.1.1,e.2⟩)
  refine (c.product b).rename (f := fun x => (handle K x.val,leg x)) ?_ ?_
  · intro s x d
    exact ⟨trivial,fun t => ⟨memB t x,allowed d.1.2 (D t x) (a x)⟩⟩
  intro s x y _ _ e
  have u : K.V ∩ x.val.Γ.V = K.V ∩ y.val.Γ.V := congrArg Subtype.val e.1
  have same : ∀ z ∈ K.V, z ∈ x.val.Γ.V ↔ z ∈ y.val.Γ.V := by
    intro z i
    exact ⟨fun t => (u ▸ (⟨i,t⟩ : z ∈ K.V ∩ x.val.Γ.V) : z ∈ K.V ∩ y.val.Γ.V).2,
      fun t => (u.symm ▸ (⟨i,t⟩ : z ∈ K.V ∩ y.val.Γ.V) : z ∈ K.V ∩ x.val.Γ.V).2⟩
  have l : ∀ t, linear (leg x t) (leg y t) := e.2
  unfold linear at l
  choose sv se le using l
  exact ⟨_,_,glue_coloured (ψ := ψ) (Γ₀ := fun _ => p.val.Γ) (D₀ := fun t => D t p)
    (hF := F) (flip := flip) (P₁ := x.val) (P₂ := y.val) (D₁ := fun t => D t x)
    (D₂ := fun t => D t y) (hA₁ := a x) (hA₂ := a y) (a₀ := a₀) le z same cover⟩

#print axioms glue
end Slice

end Paint

end
end SCG.GMT
