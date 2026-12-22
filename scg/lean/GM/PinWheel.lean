import GM.PinTag
import GM.PinShrink

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
open SCG.Buchholz Topology GM10 GM11 GM19.TangleDatum
namespace Pins
open Rim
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

def spin (χ : ColourScheme S α) (hX : IsSurface ↥Fᶜ) (hC : ConnectedSpace ↥Fᶜ)
    (Φ : GM19.Frame ↥Fᶜ) (h : Ω.IsWQO) (b : ℕ) (a₀ : α) :
    Recode χ (scheme χ hX hC Φ h b a₀) inject :=
  ⟨.inl,.inl,Sum.inl_injective,Sum.inl_injective,fun _ => rfl,fun _ => rfl,rfl,rfl⟩

omit [T2Space S] in
theorem Budget.wheel (g : Budget T (q::v)) (z : ArmOrder highCharge Ω W) :
    Budget (setOfLabels T q W hX hC Φ z.global b a₀) (v.map inject) := by
  have t := g.tail
  let r := spin χ hX hC Φ z.global b a₀
  have k : ∀ s a, (setOfLabels T q W hX hC Φ z.global b a₀).main.on s a →
      ∃ y, (trim T q).main.on s y ∧ inject y = a := by
    rintro _ _ ⟨_,i,_,rfl⟩
    exact ⟨_,i,rfl⟩
  refine ⟨⟨r.paid k t.funded.main,?_⟩,r.legal t.legal,⟨r.transfer t.clean.some k⟩⟩
  intro t
  change Paid highCharge (longSupply α W b)
    (if Φ.isLong t.val then longOrder α Ω b else QuasiOrder.single (.inl a₀)).le
  rw [ite_eq_left (show Φ.isLong t.val from t.property.2)]
  exact long_paid z.cost _ _

variable [Nonempty ↥Fᶜ]
  {hp : p.IsCutFrame Φ Z ε} {cp : ∀ Y, (p.fr Y).ρ ≤ b}
  {vp : ∀ Y i, i < (p.fr Y).R.k → ξ ((p.fr Y).secArm i) ∈ Ω.E}

theorem Few.piece (g : Few N q p.Q) :
    Few N (inject q) (Rim.piece p ξ hp h a₀ cp vp) := by
  refine g.transport (Set.preimage Subtype.val) ?_
  rintro t ⟨i,k,l⟩
  obtain ⟨e,m,w,y,_,d,u,_⟩ := p.lift_φ ε i k (fun _ _ => a₀) a₀ Z
  let r := spin χ p.isSurface p.connected Φ h b a₀
  change matchAt (scheme χ p.isSurface p.connected Φ h b a₀)
    (inject q) _ (colour p ξ a₀ Z t) at l
  rw [colour,ite_eq_left k,y,d] at l
  refine ⟨e,⟨m,u,?_⟩,w.symm⟩
  cases q with
  | inl a => exact ⟨l.1,r.le₂.mp l.2⟩
  | inr a => exact ⟨l.1,r.le₃.mp l.2⟩

#print axioms Few.piece
#print axioms Budget.wheel

end Pins
end Paint

end
end SCG.GMT
