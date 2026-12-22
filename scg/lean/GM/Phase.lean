import GM.Interior
import GM.PaintResidual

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

structure Phase (m : Account T d) (cap : IsCappedSurface S Shat) (f : Base P Q) : Prop where
  small : d < Λ
  outer : BeforeCost (cost cap d)
  inner : BeforeLevel (cost cap d) j (m.level cap)
  prior : Imports f (ticket (internal (cost cap d)) j (m.level cap))

namespace Phase

theorem simple (p : Phase m cap f) (n : Account T' d') (c : IsCappedSurface S' Shat')
    (h : IsSimplerThan Shat' Shat) (v : d' ≤ Hessenberg.plus d d)
    {A : Set (ColouredPainting χ')} (g : Together A) :
    Light ((T'.pull f).accepted A) linear := by
  have u := reserve_smaller (difficulty_lt h) v
  have e := v.trans_lt (Hessenberg.plus_small _ p.small p.small)
  exact Imports.use p.prior ((p.outer.solve n c e u g).descend u (reserve_lt p.small _).le)
    le_self_add

theorem fewer (p : Phase m cap f) (n : Account T' d) (c : IsCappedSurface S' Shat')
    (h : Shat' ≃ₜ Shat) (v : numCuffs S' < numCuffs S)
    {A : Set (ColouredPainting χ')} (g : Together A) :
    Light ((T'.pull f).accepted A) linear := by
  refine BeforeLevel.imported p.inner p.prior n c p.small ?_ ?_ g
  · unfold cost
    rw [difficulty_same h]
  unfold Account.level
  rw [difficulty_same h]
  exact Slots.cuffs v

theorem refineSides (p : Phase m cap f) {χ' : ColourScheme S β} {W : Palette P χ'}
    (n : Account W d) (v : n.slots.value < m.slots.value ∨
      n.slots.value = m.slots.value ∧ χ'.Φ.shortSides.ncard < χ.Φ.shortSides.ncard)
    {A : Set (ColouredPainting χ')} (g : Together A) :
    Light ((W.pull f).accepted A) linear := by
  refine BeforeLevel.imported p.inner p.prior n cap p.small rfl ?_ g
  rcases v with u|⟨e,u⟩
  · exact Slots.sides u
  exact Slots.shorts e u

end Phase

#print axioms Phase.simple
#print axioms Phase.fewer
#print axioms Phase.refineSides

end Paint

end
end SCG.GMT
