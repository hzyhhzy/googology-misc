import HardyGM.MarginLoop
import HardyGM.MarginCalc

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz Costs Rates Initial
namespace PaintCost
variable {F' Z : ℕ → Fare} {σ : StepRate} {fixed : Bool} {n q : ℕ}

theorem barrier_elementary : Elementary barrier :=
  ((Elementary.const 5).pow (((Elementary.const 2).mul Elementary.var).add
    (Elementary.const 2))).mul (Elementary.const 4)

theorem child_elementary : Elementary child := by
  have a : Elementary (tower commonHeight) := ⟨_,fun _ => le_rfl⟩
  have b : Elementary radius :=
    Elementary.var.max ((Elementary.const 3).mul (a.comp (Elementary.var.add Elementary.var)))
  have h := (b.max barrier_elementary).add (Elementary.const 1)
  have k : Elementary branches := (Elementary.const 6).mul ((Elementary.const 8).mul (h.mul h))
  have s : Elementary (fun m => sheets m (branches m)) :=
    (((Elementary.const 6).mul Elementary.var).add ((Elementary.const 6).mul k)).add
      (Elementary.const 1)
  exact k.max ((Elementary.var.add k).mul s)

def SmallPage (q : ℕ) (fixed : Bool) (n : ℕ) :=
  ∃ V, Costs.Uniform V ∧ FullPage fixed n V ∧ Limit q (fun m => (V m).margin)

theorem next_small (t : ∀ m, child m ≤ σ m) (s : Limit q (depth σ))
    (a : Costs.Uniform F') (b : Costs.Uniform Z)
    (old : FullPage fixed n F') (ori : fixed = false → FullPage true (2*(n+1)) Z)
    (u : Limit q (fun m => (F' m).margin)) (v : Limit q (fun m => (Z m).margin)) :
    SmallPage q fixed (n+1) := by
  obtain ⟨c,r⟩ := ((u.comp (Limit.elementary _ child_elementary)).add v).joint
    (Limit.elementary _ barrier_elementary)
  let w d := 7*repeatFrom (pulse (q+2)) c (d+c)+20
  have hm : Monotone w := fun _ _ e =>
    Nat.add_le_add_right (Nat.mul_le_mul_left 7
      (repeatFrom.grow (pulse.mono _) (Nat.add_le_add_right e c) c)) _
  have z : ∀ m d, m ≤ d → (F' (child m)).margin + (Z m).margin + 6*barrier m + 20 ≤ w d := by
    intro m d e
    obtain ⟨i,j⟩ := r _ (Nat.le_add_left c d) m (e.trans (Nat.le_add_right ..))
    change (F' (child m)).margin + (Z m).margin ≤ _ at i
    unfold w
    omega
  obtain ⟨V,h,o,l⟩ := next_shaded a b t old ori hm z
  have p : Limit q w := ((Limit.const 7).mul
    ((Limit.iter c).comp (Limit.var.add (Limit.const c)))).add (Limit.const 20)
  exact ⟨V,h,o,((p.comp s).mul s).of_le l⟩

theorem base_small (q : ℕ) (fixed : Bool) : SmallPage q fixed 0 := by
  obtain ⟨τ,g⟩ := surface_complete
  refine ⟨_,page_uniform τ,?_,Limit.const 5⟩
  intro N m _ j P α S Shat _ _ _ χ M u₀ rot D A v cap t len y u _ p y' q r k Q f
  exact PageSpec.initial (G₀ := fun _ _ => True) g cap t len y u trivial p y' q r f

theorem static_small (t : ∀ m, child m ≤ σ m) (s : Limit q (depth σ)) (n : ℕ) :
    SmallPage q true n := by
  induction n with
  | zero => exact base_small _ _
  | succ n ih =>
    obtain ⟨_,h,r,u⟩ := ih
    exact next_small t s h h r (by intro e; cases e) u u

theorem dynamic_small (t : ∀ m, child m ≤ σ m) (s : Limit q (depth σ)) (n : ℕ) :
    SmallPage q false n := by
  induction n with
  | zero => exact base_small _ _
  | succ n ih =>
    obtain ⟨_,h,r,u⟩ := ih
    obtain ⟨_,v,b,z⟩ := static_small t s (2*(n+1))
    exact next_small t s h v r (fun _ => b) u z

theorem small_two : SmallPage 2 false 2 := by
  obtain ⟨σ,h,x⟩ := step_of_elem child_elementary
  exact dynamic_small h x.width 2

end PaintCost
#print axioms PaintCost.small_two

end
end SCG.Hardy
