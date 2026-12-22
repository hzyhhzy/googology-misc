import GM.PivotFragment
import GM.PivotMatch
import GM.GoodCuts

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

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}

open Topology GM11

variable {X Y : Place χ} {l : List S} {n : ℕ}

theorem cut (M : Pivot χ.Ω3) (t : Set S → Spin)
    (h : IsCutPlace χ K ψ l n X) : IsCutPlace χ K ψ l n (M.place t X) := by
  refine ⟨h.inter,h.roots,h.roots_range,h.anchored,?_,?_,
    fun a k => h.arms_π ((M.arms t X.P).symm a) k,?_⟩
  · rw [core]
    exact h.M_V
  · rw [core]
    exact h.M_E
  have a : (M.arms t X.P).symm '' (M.place t X).L.arms = X.L.arms :=
    image_preimage_eq _ (M.arms t X.P).symm.surjective
  have u := ncard_image_of_injective (M.place t X).L.arms (M.arms t X.P).symm.injective
  exact (u.symm.trans (congrArg Set.ncard a)).le.trans h.arms_card

variable [Nonempty S']

theorem from_fragment (hoff : ∀ x y : S', ψ x = ψ y → ψ x ∉ K.U → x = y)
    (hD : ∀ X : Place χ, IsCutPlace χ K ψ l n X → FrameData χ.Φ X.P.Γ K ψ)
    (hi : IsCutPlace χ K ψ l n X) (hj : IsCutPlace χ K ψ l n Y)
    (hflip : IsPaperFlip χ.Φ K ψ D₀.pull.frag.isSurface flip)
    (p : Pivot.flex (χ := fragScheme χ a₀ D₀ hF flip) M (fragPainting (a₀ := a₀) D₀ hF flip X.P (hD _ hi) hi.anchored)
      (fragPainting D₀ hF flip Y.P (hD _ hj) hj.anchored)) : SubMatch M (fun _ => l) X Y := by
  obtain ⟨r,w⟩ := p
  let t := fun e => r (ψ ⁻¹' e)
  have a : Linked X.P ψ t r := fun _ _ _ _ => rfl
  have z := M.fragment (hD _ hi) a hi.anchored w
  refine ⟨t,?_⟩
  have k := Slice.from_fragment hoff hD (M.cut t hi) hj hflip z
  unfold Paint.SubMatch at k
  rw [core] at k
  exact k

open Slice
theorem good (v : Visible b0 P) (a₀ : α) (F : IsFeature χ.Φ K)
    (hoff : ∀ x y : S', ψ x = ψ y → ψ x ∉ K.U → x = y)
    (hD : ∀ X : Place χ, IsCutPlace χ K ψ l n X → FrameData χ.Φ X.P.Γ K ψ)
    (q : Place χ → Prop)
    (h : ∀ X (k : IsCutPlace χ K ψ l n X) (flip : Set S' → Bool),
      IsPaperFlip χ.Φ K ψ (hD _ k).pull.frag.isSurface flip →
      ∃ B : Set (ColouredPainting (fragScheme χ a₀ (hD _ k) F flip)),
        (∀ Y (e : IsCutPlace χ K ψ l n Y), q Y →
          fragPainting (hD _ k) F flip Y.P (hD _ e) e.anchored ∈ B) ∧
        Paid b0 ((palette T a₀ (hD _ k) F flip).accepted B) (Pivot.flex (χ := fragScheme χ a₀ (hD _ k) F flip) M)) :
    Good M b0 (parcel T K ψ l n q) := by
  constructor
  · have w : IsWellBehavedPlaces {X | IsCutPlace χ K ψ l n X ∧ q X} :=
      wellBehaved_of_fragment ψ F l n a₀ hoff hD q
      (fun seq _ e flip _ => static_seq (fun i =>
        fragPainting (a₀ := a₀) (hD _ (e 0)) F flip (seq i).P (hD _ (e i)) (e i).anchored))
    apply IsWellBehavedPlaces.mono w
    rintro X ⟨s,i,j,_⟩
    exact ⟨i,j⟩
  refine Pivot.priced_submatch (L := parcel T K ψ l n q) (πL := fun _ => l) (n := l.length) ?_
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
  exact Pivot.from_fragment hoff hD i j w g

#print axioms good

end Pivot

end Paint

end
end SCG.GMT
