import GM.GuestStage
import GM.PinPieces

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
open SCG.Buchholz Topology GM10 GM11 GM19.TangleDatum
namespace Pivot.Guests
open Rim Pins
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] [T2Space S] [T2Space Shat]
  {α β I : Type} {χ : ColourScheme S α} {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {Ω : QuasiOrder β} {A : Set (ColouredPainting χ)}
  {D D' : TangleDatum cap χ} {F : Set S} {Z : Set ↥Fᶜ} {Φ : GM19.Frame ↥Fᶜ}
  {ε : Set ↥Fᶜ → Bool} {p : GM19.Slice F D} {r : GM19.Slice F D'}
  {b n : ℕ} {W : SCG.Upper.Family P β} {a₀ : α} {s : P.Pt}
  {T : Palette P χ} {d : O}

variable {q : α ⊕ α} {v : List (α ⊕ α)} {N : ℕ} {ξ : Arrows D β}
  {hX : IsSurface ↥Fᶜ} {hC : ConnectedSpace ↥Fᶜ} {h : Ω.IsWQO}

variable {rot : Pivot χ.Ω3}

omit [T2Space S] in
theorem Access.wheel (a : Access rot T (q::v)) (z : ArmOrder highCharge Ω W) :
    Access (χ := scheme χ hX hC Φ z.global b a₀) (Gate.extend (χ := χ) β rot)
      (setOfLabels T q W hX hC Φ z.global b a₀) (v.map inject) := by
  refine a.tail.send (spin χ hX hC Φ z.global b a₀) (Gate.extends_in (χ := χ) β rot) ?_
    (a.toBudget.wheel z)
  exact fun _ _ => ⟨fun ⟨x,k,_,e⟩ => ⟨x,k,e⟩,fun ⟨x,k,e⟩ => ⟨x,k,trivial,e⟩⟩

def compareChart (rot : Pivot χ.Ω3) (hd : χ.IsDisjoint) (x y : Chart cap χ Ω F b) :=
  rot.outline Ω (x.view hd) (y.view hd)


variable {fixedN V : Set ↥Fᶜ} {t : ↥Fᶜ → Option ZData}
  {x y : Chart cap χ Ω F b} {ω : Ω.IsWQO}
variable {d' : O}
-- Adapted from GraphMinor/GM19/Section14ae.lean (Family.exists_pair).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem aligned_bound [Infinite α] (hd : χ.IsDisjoint)
    (cl : IsPaintingClass χ A) (l : legal χ q)
    (guard : Protected A) (rare : Scarce A N (q::v))
    (fund : Access rot T (q::v)) (ih : Earlier N v.length)
    (z : ArmOrder highCharge Ω W) (f : V.Finite) :
    Paid highCharge ((charts cap Ω T q A W b V).subset (Rim.aligned fixedN Z ε t)) (compareChart rot hd) := by
  by_cases h₀ : ∃ s x, (charts cap Ω T q A W b V).on s x ∧ Rim.aligned fixedN Z ε t x
  case neg => exact Paid.vacuous z.cost.vis _ (fun s x a => h₀ ⟨s,x,a⟩)
  obtain ⟨_,x,m,a⟩ := h₀
  have : Nonempty ↥Fᶜ := x.p.connected.toNonempty
  have : Finite ↥Z := (f.subset (a.2.1 ▸ m.2.2.2.2)).to_subtype
  obtain ⟨Φ,H⟩ := make_frame a
  let a₀ := label q
  let χ' := scheme χ x.p.isSurface x.p.connected Φ z.global b a₀
  let g : ∀ x : Chart cap χ Ω F b, Rim.aligned fixedN Z ε t x → ColouredPainting χ' :=
    fun y r => piece y.p y.ξ (H y r) z.global a₀ y.bound y.valid'
  let B : Set (ColouredPainting χ') :=
    {o | ∃ (y : Chart cap χ Ω F b) (r : Rim.aligned fixedN Z ε t y), y.D.P ∈ A ∧ o = g y r}
  obtain ⟨c⟩ := x.p.nonempty_capped
  have p : Protected B := by
    rintro _ ⟨y,r,i,rfl⟩
    have z := guard _ (cl.image_mem _ i _ _ y.p.hf.symm y.p.isImage)
    exact z.fragment y.p.fd _
  have c' : Scarce B N (v.map inject) := by
    rintro _ ⟨y,r,i,rfl⟩ u e
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp e
    exact (rare _ (cl.image_mem _ i _ _ y.p.hf.symm y.p.isImage) _
      (List.mem_cons_of_mem _ k)).piece
  let W' := setOfLabels T q W x.p.isSurface x.p.connected Φ z.global b a₀
  have corePay : Paid highCharge (W'.accepted B) (Pivot.flex (χ := χ') (Gate.extend (χ := χ) β rot)) :=
    ih _ _ c (List.length_map ..) rfl rfl _ (fund.wheel z) p c'
  have tagPay : Paid highCharge (SCG.Upper.Family.pi (fun _ : ↥Z => W.pair W))
      (each (fun _ => SCG.Upper.both Ω.le Ω.le)) :=
    Paid.pi z.cost.vis (fun _ => z.cost.product z.cost)
  refine (corePay.product tagPay).represent
    (fun x y => ∃ a : Rim.aligned fixedN Z ε t x, y = (g x a,accessory a)) ?_ ?_
  · rintro s y ⟨⟨⟨m,v⟩,c,r,_⟩,a⟩
    exact ⟨(g y a,accessory a),⟨⟨⟨y,a,m,rfl⟩,allowed (hp := H y a) (vp := y.valid') (cp := y.bound)
      v r.on l c⟩,accessory_on a r⟩,a,rfl⟩
  rintro x y _ _ ⟨a,rfl⟩ ⟨c,rfl⟩ ⟨o,s⟩
  exact Gate.back (hp := H x a) (hr := H y c) (cp := x.bound) (cr := y.bound)
    (vp := x.valid') (vr := y.valid') (h := z.global) (a₀ := a₀)
    a.2.2.1 c.2.2.1 (special a c s) o hd

-- Adapted from GraphMinor/GM19/Section14af.lean (exists_pair_slices).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem chart_bound [Infinite α] (hd : χ.IsDisjoint)
    (cl : IsPaintingClass χ A) (l : legal χ q)
    (guard : Protected A) (rare : Scarce A N (q::v))
    (fund : Access rot T (q::v)) (ih : Earlier N v.length)
    (z : ArmOrder highCharge Ω W) (f : V.Finite) :
    Paid highCharge (charts cap Ω T q A W b V) (compareChart rot hd) := by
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
    (fun y i => Rim.aligned i.val.1 i.val.2.1 (ε i) (t i) y)
    (fun i => aligned_bound hd cl l guard rare fund ih z f) ?_
  rintro s y ⟨_,_,_,n,r⟩
  let i : ↥M := ⟨(y.p.markN,y.p.markZ,fun C => y.p.cuffDir C.val,fun z => y.p.ztag z.val),
    n,r,mem_univ _,fun z => y.p.ztag_mem y.bound z.val⟩
  refine ⟨i,rfl,rfl,fun C h => ?_,fun x h => ?_⟩
  · simp only [ε,dite_eq_left h,i]
  simp only [t,dite_eq_left (r h),i]

#print axioms chart_bound

end Pivot.Guests
end Paint

end
end SCG.GMT
