import GM.CutMatch
import GM.MovingPlaces
import GraphMinor.GM19.Section2Proved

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

theorem static (χ : ColourScheme S α) : ¬χ.IsBad := by
  obtain ⟨Shat,t,⟨cap⟩⟩ := exists_cappedSurface _ _ χ.isSurface χ.connected rfl
  exact theorem_3_1_proof cap χ

theorem static_good (χ : ColourScheme S α) : ¬χ.IsOrientedlyBad := by
  rintro ⟨P,h,_⟩
  exact static χ ⟨P,h⟩

theorem static_seq (q : ℕ → ColouredPainting χ) : ∃ i j, i < j ∧ linear (q i) (q j) := by
  by_contra! h
  exact static χ ⟨q,fun i j e => h i j e⟩

theorem static₁ (Shat : Type) [TopologicalSpace Shat] : ConditionS1.{0,0} Shat :=
  fun _ _ _ _ _ χ _ _ => static χ

theorem static₂ (χ : ColourScheme S α) (cap : IsCappedSurface S Shat) : ConditionS2 χ cap :=
  fun _ _ _ _ χ' _ _ _ _ _ => static_good χ'

theorem static₃ (χ : ColourScheme S α) (cap : IsCappedSurface S Shat) : ConditionS3 χ cap :=
  fun _ _ _ _ χ' _ _ _ _ _ => static_good χ'

theorem static₄ (χ : ColourScheme S α) : ConditionS4 χ :=
  fun _ _ χ' _ => static_good χ'

#print axioms static_seq
#print axioms static₂

end Paint

end
end SCG.GMT
