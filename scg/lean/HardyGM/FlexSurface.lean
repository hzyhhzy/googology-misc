import HardyGM.Caps
import HardyGM.Wallet
import HardyGM.Catalog
import GM.ThinSharp

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

/-- Quantitative GM XIX input at the end of the graded surface reduction.
The original active three-letters are charged separately from the arbitrary
labels carried by the completions. -/
def Sharp (m : ℕ) (F : Fare) :=
  ∀ {j : ℕ} {P : Upper.Frame j} {I S Ω : Type} [TopologicalSpace S]
    [Preorder Ω] [WellQuasiOrderedLE Ω] (_hS : IsSurface S) (_hc : ConnectedSpace S)
    {a₀ b₀ c₀ n : ℕ}, a₀ ≤ m → b₀ ≤ m → c₀ ≤ m → n ≤ m →
    Nonempty (S ≃ₜ SurfaceModel a₀ b₀ c₀) →
    ∀ {w : Lane} {c i : ℕ} {M : P.Pt → ℕ} {a : O}
      {A : Motion Ω} {q : Ω} {Y U : Family P (Stamped Ω)}
      {value h : Stamped Ω → ℕ} {D : Family P I} {time L z : I → ℕ}
      (Γ : I → GM19.Painting S) (φ : I → Set S → Ω),
    Ready F P M w c → apex ≤ w.step i →
    Posted w c Y (Stamped.rel (· ≤ ·)) M i value →
    Metered U (Stamped.rel (· ≤ ·)) M 0 h a → a ≤ Ω₃ →
    (∀ t v, Paint.Bare.Action A (permit U h t v) q) →
    OrderedSize time z → (∀ x, 0 < L x) →
    (∀ s x, D.on s x → F.initial w.top ≤ z x ∧
      (Γ x).V.ncard ≤ z x ∧ (Γ x).E.ncard ≤ z x) →
    (∀ s x, D.on s x → Paint.Bare.Plan
      (permit Y value (time x) (L x)) (permit U h (time x) (L x))
      s n q (Γ x) (φ x)) →
    (∀ x, (Γ x).IsInternallyThreeConnected) →
    Posted w c D (Records (Paint.Bare.loose A Γ φ) time) M (i+F.steps)
      (fun x => F.gain (z x)*L x)

end Flex
end
end SCG.Hardy
