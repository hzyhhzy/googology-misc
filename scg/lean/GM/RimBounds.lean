import GM.RimPieces

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
open SCG.Buchholz Topology GM10 GM11 GM19.TangleDatum
namespace Rim
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] [T2Space S] [T2Space Shat]
  {α β I : Type} {χ : ColourScheme S α} {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {Ω : QuasiOrder β} {A : Set (ColouredPainting χ)}
  {D D' : TangleDatum cap χ} {F : Set S} {Z : Set ↥Fᶜ} {Φ : GM19.Frame ↥Fᶜ}
  {ε : Set ↥Fᶜ → Bool} {p : GM19.Slice F D} {r : GM19.Slice F D'}
  {b n : ℕ} {W : SCG.Upper.Family P β} {a₀ : α} {s : P.Pt}
  {T : Palette P χ} {d : O}

variable {q : α ⊕ α} {ξ : Arrows D β} {η : Arrows D' β}
  {hX : IsSurface ↥Fᶜ} {hC : ConnectedSpace ↥Fᶜ} {h : Ω.IsWQO}

variable {N V : Set ↥Fᶜ} {t : ↥Fᶜ → Option ZData}
  {x y : Chart cap χ Ω F b} {ω : Ω.IsWQO}
variable {d' : O}
-- Adapted from GraphMinor/GM19/Section14af.lean (exists_pair_slices).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem chart_bound [Infinite α] (hd : χ.IsDisjoint)
    (cl : IsPaintingClass χ A) (l : legal χ q)
    (v : Meter (T.cut q) (insideRel χ) d) (k : BeforeCost d')
    (u : d < Λ) (e : cost cap d < d') (w : (internal (cost cap d)).start ≤ b0.start)
    (z : ArmOrder b0 Ω W) (f : V.Finite) :
    Paid b0 (charts cap Ω T q A W b V) (cmp hd) := by
  by_cases h : ∃ s x, (charts cap Ω T q A W b V).on s x
  case neg => exact Paid.vacuous z.cost.vis _ (fun s x a => h ⟨s,x,a⟩)
  obtain ⟨_,x,_⟩ := h
  have : Finite ↥(cuffs ↥Fᶜ) := (cuff_statement _ x.p.isSurface).2.1.to_subtype
  have : Finite ↥V := f.to_subtype
  have hfB := ((finite_zdataSet b).image (some : ZData → Option ZData)).insert none
  let M := 𝒫 V ×ˢ 𝒫 V ×ˢ (univ : Set (↥(cuffs ↥Fᶜ) → Bool)) ×ˢ
    {t : ↥V → Option ZData | ∀ i, t i ∈ insert none (some '' zdataSet b)}
  have hM : M.Finite := f.finite_subsets.prod (f.finite_subsets.prod
    (finite_univ.prod (Set.Finite.pi' (ι := ↥V) (t := fun _ => insert none (some '' zdataSet b))
      (fun _ => hfB))))
  have : Finite ↥M := hM.to_subtype
  let ε (i : ↥M) : Set ↥Fᶜ → Bool :=
    fun C => if h : C ∈ cuffs ↥Fᶜ then i.val.2.2.1 ⟨C,h⟩ else false
  let t (i : ↥M) : ↥Fᶜ → Option ZData :=
    fun x => if h : x ∈ V then i.val.2.2.2 ⟨x,h⟩ else none
  refine Paid.tile z.cost.vis
    (fun y i => aligned i.val.1 i.val.2.1 (ε i) (t i) y)
    (fun i => aligned_bound hd cl l v k u e w z f) ?_
  rintro s y ⟨_,_,_,n,r⟩
  let i : ↥M := ⟨(y.p.markN,y.p.markZ,fun C => y.p.cuffDir C.val,fun z => y.p.ztag z.val),
    n,r,mem_univ _,fun z => y.p.ztag_mem y.bound z.val⟩
  refine ⟨i,rfl,rfl,fun C h => ?_,fun x h => ?_⟩
  · simp only [ε,dite_eq_left h,i]
  simp only [t,dite_eq_left (r h),i]

#print axioms chart_bound

end Rim
end Paint

end
end SCG.GMT
