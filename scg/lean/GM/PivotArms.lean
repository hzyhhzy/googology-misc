import GM.PivotPlaces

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

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}

variable {X Y : Place χ} {τ : Arm X.P.Γ → Arm Y.P.Γ}


def arms (M : Pivot χ.Ω3) (t : Set S → Spin) (x : ColouredPainting χ) :
    Arm x.Γ ≃ Arm (M.rep t x).Γ where
  toFun a := ⟨a.minus,a.compl,a.isSeparation,a.π,a.π_nodup,a.π_set⟩
  invFun a := ⟨a.minus,a.compl,a.isSeparation,a.π,a.π_nodup,a.π_set⟩
  left_inv _ := rfl
  right_inv _ := rfl

def place (M : Pivot χ.Ω3) (t : Set S → Spin) (X : Place χ) : Place χ :=
  ⟨X.disjoint,M.rep t X.P,(M.arms t X.P).symm ⁻¹' X.L.arms,
    X.L.finite_arms.preimage (M.arms t X.P).symm.injective.injOn,
    fun _ a _ b h => X.L.disjoint_arms _ a _ b ((M.arms t X.P).symm.injective.ne h)⟩

theorem roots (M : Pivot χ.Ω3) (t : Set S → Spin) (X : Place χ) :
    (M.place t X).L.rooted = X.L.rooted := by
  ext z
  exact ⟨fun ⟨u,h,e⟩ => ⟨(M.arms t X.P).symm u,h,e⟩,
    fun ⟨u,h,e⟩ => ⟨M.arms t X.P u,h,e⟩⟩

theorem core (M : Pivot χ.Ω3) (t : Set S → Spin) (X : Place χ) :
    (M.place t X).L.M = X.L.M := by
  rw [← (M.place t X).L.core_eq,roots]
  exact X.L.core_eq

theorem Outline.lift (h : M.Outline t X Y τ) :
    IsOutline (M.place t X) Y (τ ∘ (M.arms t X.P).symm) := by
  obtain ⟨m,i,v,g,a,l,b,c,r⟩ := h
  refine ⟨fun _ u => m _ u, fun _ u _ w e => (M.arms t X.P).symm.injective (i u w e),
    v,g,?_,?_,fun _ u => b _ u,?_,?_⟩
  · rw [core]
    exact a
  · rw [core]
    exact l
  · rw [core]
    exact fun _ u => c _ u
  rw [core]
  exact r

#print axioms Outline.lift

end Pivot

end Paint

end
end SCG.GMT
