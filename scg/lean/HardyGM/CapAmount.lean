import HardyGM.CapCalc
import HardyGM.MarginDepth

namespace SCG.Hardy
open scoped Classical
noncomputable section

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint Upper Buchholz Costs Rates
namespace PaintCost
variable {F' Z : ℕ → Fare} {f g : ℕ → ℕ} {fixed : Bool} {n q : ℕ}

/-- The functions below bound the number of initial Ω layers. In
particular they are independent of all choices of finite schedules. -/
def stillCost : ℕ → ℕ → ℕ
  | 0 => fun _ => 5
  | n+1 => faceCost (stillCost n) (fun _ => 0)

def movingCost : ℕ → ℕ → ℕ
  | 0 => fun _ => 5
  | n+1 => faceCost (movingCost n) (stillCost (2*(n+1)))

theorem zero_capped (fixed : Bool) :
    ∃ V, Costs.Uniform V ∧ CapPage fixed 0 V (fun _ => 5) := by
  obtain ⟨τ,g⟩ := surface_complete
  refine ⟨_,page_uniform τ,?_⟩
  intro N m μ _ _ j P α S Shat _ _ _ χ M u₀ rot D A v cap t len y u _ p y' q r k Q f
  exact PageSpec.initial (G₀ := fun _ _ => True) g cap t len y u trivial p y' q r f

theorem fixed_capped (n : ℕ) :
    ∃ V, Costs.Uniform V ∧ CapPage true n V (stillCost n) := by
  induction n with
  | zero => exact zero_capped _
  | succ n ih =>
    obtain ⟨V,h,r⟩ := ih
    exact next_capped (f₂ := fun _ => 0) h h r (by intro e; cases e)

theorem mobile_capped (n : ℕ) :
    ∃ V, Costs.Uniform V ∧ CapPage false n V (movingCost n) := by
  induction n with
  | zero => exact zero_capped _
  | succ n ih =>
    obtain ⟨V,h,r⟩ := ih
    obtain ⟨Z,u,o⟩ := fixed_capped (2*(n+1))
    exact next_capped h u r (fun _ => o)

theorem open_capped (a : ∃ V, Costs.Uniform V ∧ CapPage fixed n V f) :
    ∃ V, Costs.Uniform V ∧ FullPage fixed n V ∧ ∀ m, (V m).margin ≤ f m := by
  obtain ⟨V,y,h⟩ := a
  refine ⟨_,trim_uniform y f,?_,fun _ => trim_le ..⟩
  intro N m t j P α S Shat _ _ _ χ M u₀ rot D A v cap l len g u _ p y' q r k Q f'
  have : T2Space S := χ.isSurface.2.1
  have z := (Rates.Features.perimeter χ.isSurface χ.Φ).1.trans u
  intro I X
  exact h t t cap l len g u ⟨g,z⟩ p y' q r f' X

theorem reach_elementary : Elementary reach := by
  have d : Elementary (fun n => 2*4*5^(2*n)) :=
    (Elementary.const (2*4)).mul ((Elementary.const 5).pow ((Elementary.const 2).mul Elementary.var))
  have h := ((Elementary.const 4).mul d).add (Elementary.const 5)
  exact weight_elementary.max ((Elementary.const 2).mul
    (((Elementary.const 3).mul h).mul (Elementary.var.add weight_elementary)))

theorem face_elementary (a : Elementary f) (b : Elementary g) : Elementary (faceCost f g) :=
  ((((a.comp reach_elementary).add (b.comp weight_elementary)).add
    ((Elementary.const 6).mul barrier_elementary)).add (Elementary.const 20)).mul
      (weight_elementary.add (Elementary.const 1))

theorem still_elementary (n : ℕ) : Elementary (stillCost n) := by
  induction n with
  | zero => exact Elementary.const _
  | succ n ih => exact face_elementary ih (Elementary.const 0)

theorem moving_elementary (n : ℕ) : Elementary (movingCost n) := by
  induction n with
  | zero => exact Elementary.const _
  | succ n ih => exact face_elementary ih (still_elementary _)

theorem small_elementary : SmallPage 0 false 2 := by
  obtain ⟨V,h,p,b⟩ := open_capped (mobile_capped 2)
  exact ⟨V,h,p,Initial.Limit.elementary 0 ((moving_elementary _).of_le b)⟩

end PaintCost
#print axioms PaintCost.small_elementary

end
end SCG.Hardy
