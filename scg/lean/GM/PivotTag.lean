import GM.Push
import GM.PivotStage
import GM.PivotBoth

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

namespace Pivot
variable {rot : Pivot χ.Ω3}

variable {i : α → β} {U : QuasiOrder α}
  {T : Palette P χ} {χ' : ColourScheme S β} {spin : Pivot χ'.Ω3} {l : LabelMap χ χ'}
  {t : Set S → Spin}

def map (z : Pivot U) (i : α → β) (k : Function.Injective i) : Pivot (U.map i k) where
  toMotion := z.push i k
  compat := by
    rintro _ _ ⟨x,y,rfl,rfl,r⟩
    have a := z.pushed k
    exact ⟨(a x).1.trans ((z.compat _ _ r).1.trans (a y).1.symm),
      fun p => ⟨_,_,(a x).2 p,(a y).2 p,(z.compat _ _ r).2 p⟩⟩
  valid := by
    rintro p _ ⟨x,h,rfl⟩
    exact ⟨_,z.valid p _ h,((z.pushed k x).2 p).symm⟩

theorem agrees (e : rot.Extends spin.toMotion l.f3) (t : Set S → Spin)
    (x : ColouredPainting χ) :
    IsColouredImage (Homeomorph.refl S) (l.map (rot.rep t x)) (spin.rep t (l.map x)) := by
  refine ⟨by simp; rfl,by simp; rfl,?_,?_⟩
  · intro a m
    simp
    change (spin.rep t (l.map x)).Γ.γ a = (rot.rep t x).Γ.γ a
    rw [γ,γ]
    by_cases d : (tilde a).ncard = 3
    · change spin.word _ (l.col x a) (x.Γ.γ a) = _
      rw [l.col_three _ (inner_three (x := x) m d) d,e.word]
    rw [step,ite_eq_right d,Motion.word_one,Motion.word_one]
    rfl
  intro a m
  simp
  change spin.act (step t a) (l.col x a) = l.col (rot.rep t x) a
  by_cases d : (tilde a).ncard = 3
  · have v := inner_three (x := x) m d
    rw [l.col_three _ v d,l.col_three _ v d,φ,(e _).2]
  unfold LabelMap.col
  simp only [φ,step,ite_eq_right d,spin.one,rot.one]

theorem from_map [T2Space S] (e : rot.Extends spin.toMotion l.f3)
    (a : spin.flex (l.map x) (l.map y)) : rot.flex x y := by
  obtain ⟨t,w⟩ := a
  have z := IsFramePreservingHomeo.refl' χ'.Φ
  have k : aligned χ' (l.map y) (l.map y) :=
    ⟨_,z,by simp,by simp,by simp,by simp⟩
  obtain ⟨v,g,h⟩ := aligned.back ⟨_,z,agrees e t x⟩ k w
  exact ⟨t,v,g,l.of_map h⟩

open Separate

def tag (rot : Pivot χ.Ω3) (j : Set S → ℕ) : Pivot (scheme χ j).Ω3 :=
  rot.map (put 1) (put_inj _)

theorem tag_ext (rot : Pivot χ.Ω3) (j : Set S → ℕ) :
    rot.Extends (tag (χ := χ) rot j).toMotion (mark χ j).f3 := rot.pushed (put_inj 1)

theorem tag_tri (j : Set S → ℕ) {a} (h : (adjust j T).tri.on s a) :
    ∃ b, T.tri.on s b ∧ put 1 b = a := by
  obtain ⟨(b|b),u,_,z⟩ := h
  · cases z
  exact ⟨_,u,Sum.inr.inj z⟩

theorem Room.tag (a : rot.Room T) (j : Set S → ℕ) :
    (Pivot.tag (χ := χ) rot j).Room (adjust j T) := by
  intro s b h u
  obtain ⟨c,y,rfl⟩ := tag_tri j h
  obtain ⟨p,g,k⟩ := a s c y (((tag_ext (χ := χ) rot j) c).1.mp u)
  exact ⟨p,g,_,k,trivial,congrArg Sum.inr (((tag_ext (χ := χ) rot j) c).2 p).symm⟩

theorem Mobile.tag (a : rot.Mobile T) (j : Set S → ℕ) :
    (Pivot.tag (χ := χ) rot j).Mobile (adjust j T) := by
  intro s b h
  obtain ⟨c,y,rfl⟩ := tag_tri j h
  exact ((tag_ext (χ := χ) rot j c).1).mpr (a s _ y)

#print axioms from_map
#print axioms Room.tag

end Pivot

end Paint

end
end SCG.GMT
