import GM.HeadStep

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



open Topology
def Protected (A : Set (ColouredPainting χ)) := ∀ x ∈ A, Companions x.Γ
variable [T2Space S] [T2Space S'] {g : S ≃ₜ S} {K : GM19.Drawing S}
  {ψ : S' → S} {Γ : GM19.Painting S} {c h : Set S}

theorem Companions.image (p : Companions x.Γ) (e : IsColouredImage g x y) :
    Companions y.Γ := by
  intro t w k d
  rw [e.E_eq] at w
  obtain ⟨a,m,rfl⟩ := w
  rw [ncard_tilde_image] at k
  rw [tilde_image_homeo] at d
  have l : Disjoint (tilde a) (bd S) := by
    refine disjoint_left.mpr fun z u f => disjoint_left.mp d (mem_image_of_mem g u) ?_
    rw [← image_bd g]
    exact mem_image_of_mem g f
  obtain ⟨b,n,i,t,r⟩ := p _ m k l
  refine ⟨g '' b,?_,?_,?_,?_⟩
  · rw [e.E_eq]; exact mem_image_of_mem _ n
  · exact isInternal_iff_not_border.mpr fun v => isInternal_iff_not_border.mp i
      ((isBorder_image g).mp v)
  · rw [ncard_tilde_image,t]
  rw [tilde_image_homeo,tilde_image_homeo]
  exact image_mono r

theorem Protected.close (u : Protected A) : Protected (classOf A) := by
  rintro _ ⟨x,m,g,_,e⟩
  exact (u x m).image e

theorem share_end (p : PullData Γ K ψ) (_i : h ∈ Γ.E) (n : (tilde h).ncard = 2)
    (v : tilde h ⊆ IsCuttingFragment.R ψ) : (ψ ⁻¹' h).Nonempty := by
  obtain ⟨z,u⟩ := nonempty_of_ncard_ne_zero (show (tilde h).ncard ≠ 0 by omega)
  have w : z ∈ closure h := u.1
  obtain ⟨a,⟨b,_,rfl⟩,m⟩ := mem_closure_iff.mp w _ p.isOpen_R (v u)
  exact ⟨b,m⟩

theorem follow_end (p : PullData Γ K ψ) (i : c ⊆ IsCuttingFragment.R ψ)
    (u : Disjoint (tilde (ψ ⁻¹' c)) (bd S')) : tilde c ⊆ IsCuttingFragment.R ψ := by
  rw [← p.frag.image_tilde_preimage i]
  exact image_mono (fun _ z => disjoint_left.mp u z)

theorem inside_lift (p : PullData Γ K ψ) (i : c ⊆ IsCuttingFragment.R ψ)
    (j : h ⊆ IsCuttingFragment.R ψ) (u : Disjoint (tilde (ψ ⁻¹' c)) (bd S'))
    (l : tilde h ⊆ tilde c) : tilde (ψ ⁻¹' h) ⊆ tilde (ψ ⁻¹' c) := by
  intro a w
  have v : ψ a ∈ tilde h := by
    rw [← p.frag.image_tilde_preimage j]
    exact mem_image_of_mem _ w
  have f : ψ a ∈ tilde c := l v
  have m := p.frag.mem_R_iff.mp (follow_end p i u f)
  rw [← p.frag.image_tilde_preimage i] at f
  obtain ⟨b,t,e⟩ := f
  exact p.frag.injOn_interior (disjoint_left.mp u t) m e ▸ t

variable [Nonempty S']

theorem Companions.fragment (z : Companions Γ) (p : FrameData χ.Φ Γ K ψ)
    (flip : Set S' → Bool) : Companions (p.paint flip) := by
  intro e w k u
  have a : Painting.IsInternal e := isInternal_iff_not_border.mpr fun b => by
    have := ((p.paint flip).border_edge _ w b).1
    omega
  obtain ⟨c,i,b,v,rfl⟩ := p.exists_lift_of_internal flip w a
  have t := p.pull.subset_R i b v
  have g := follow_end p.pull t u
  have d : Disjoint (tilde c) (bd S) :=
    disjoint_left.mpr fun _ m l => disjoint_left.mp p.pull.frag.maps_interior_disjoint
      (g m) (Or.inl l)
  rw [p.pull.ncard_tilde i t] at k
  obtain ⟨h,j,y,l,n⟩ := z _ i k d
  have s := share_end p.pull j l (n.trans g)
  have r := p.pull.subset_R j (isInternal_iff_not_border.mp y) s
  refine ⟨ψ ⁻¹' h,(p.mem_paint_E flip).mpr
    (Or.inr ⟨h,j,isInternal_iff_not_border.mp y,s,rfl⟩),?_,?_,inside_lift p.pull t r u n⟩
  · exact disjoint_left.mpr fun _ f q => p.pull.preimage_subset_int r f q
  rw [p.pull.ncard_tilde j r,l]

#print axioms Companions.fragment
#print axioms Protected.close

end Paint

end
end SCG.GMT
