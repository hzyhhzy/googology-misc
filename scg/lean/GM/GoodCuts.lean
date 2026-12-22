import GM.Static
import GM.Phase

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
  {A : Set (ColouredPainting χ)} [T2Space S] {S' : Type} [TopologicalSpace S']
  [T2Space S'] {K : GM19.Drawing S} {ψ : S' → S} {Γ : GM19.Painting S}
  {a₀ : α} {D₀ : FrameData χ.Φ Γ K ψ} {hF : IsFeature χ.Φ K} {flip : Set S' → Bool}

open Topology GM11
variable {X Y : Place χ} {l : List S} {n : ℕ}
namespace Slice

def parcel (T : Palette P χ) (K : GM19.Drawing S) (ψ : S' → S) (l : List S) (n : ℕ)
    (q : Place χ → Prop) : Family P (Place χ) where
  on s X := IsCutPlace χ K ψ l n X ∧ q X ∧ T.Allows s X.P
  grow := by
    rintro s t X e ⟨a,b,c⟩
    exact ⟨a,b,((T.accepted univ).grow (x := X.P) e ⟨trivial,c⟩).2⟩

variable [Nonempty S']

theorem good (v : Visible b0 P) (a₀ : α) (F : IsFeature χ.Φ K)
    (hoff : ∀ x y : S', ψ x = ψ y → ψ x ∉ K.U → x = y)
    (hD : ∀ X : Place χ, IsCutPlace χ K ψ l n X → FrameData χ.Φ X.P.Γ K ψ)
    (q : Place χ → Prop)
    (h : ∀ X (k : IsCutPlace χ K ψ l n X) (flip : Set S' → Bool),
      IsPaperFlip χ.Φ K ψ (hD _ k).pull.frag.isSurface flip →
      ∃ B : Set (ColouredPainting (fragScheme χ a₀ (hD _ k) F flip)),
        (∀ Y (e : IsCutPlace χ K ψ l n Y), q Y →
          fragPainting (hD _ k) F flip Y.P (hD _ e) e.anchored ∈ B) ∧
        Paid b0 ((palette T a₀ (hD _ k) F flip).accepted B) linear) :
    Good b0 (parcel T K ψ l n q) := by
  constructor
  · have w : IsWellBehavedPlaces {X | IsCutPlace χ K ψ l n X ∧ q X} :=
      wellBehaved_of_fragment ψ F l n a₀ hoff hD q
      (fun seq _ e flip _ => static_seq (fun i =>
        fragPainting (a₀ := a₀) (hD _ (e 0)) F flip (seq i).P (hD _ (e i)) (e i).anchored))
    apply IsWellBehavedPlaces.mono w
    rintro X ⟨s,i,j,_⟩
    exact ⟨i,j⟩
  refine priced_submatch (L := parcel T K ψ l n q) (πL := fun _ => l) (n := l.length) ?_
    (fun _ _ k => ⟨le_rfl,k.1.arms_π⟩)
  by_cases p : ∃ X, IsCutPlace χ K ψ l n X
  case neg => exact Paid.vacuous v _ (fun _ X e => p ⟨X,e.1⟩)
  obtain ⟨X,k⟩ := p
  obtain ⟨flip,w⟩ := (hD _ k).exists_flip
  obtain ⟨B,r,o⟩ := h X k flip w
  refine o.represent (fun Y z => ∃ e : IsCutPlace χ K ψ l n Y,
    z = fragPainting (hD _ k) F flip Y.P (hD _ e) e.anchored) ?_ ?_
  · rintro _ Y ⟨e,u,t⟩
    exact ⟨_,⟨r Y e u,allowed t (hD _ e) e.anchored⟩,e,rfl⟩
  rintro Y Z _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ g
  exact from_fragment hoff hD i j w g

#print axioms good

end Slice

end Paint

end
end SCG.GMT
