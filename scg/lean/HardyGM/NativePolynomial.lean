import HardyGM.NativeRoute
import HardyGM.PowerShell
import HardyGM.CapGrowth
import HardyGM.NativeSecond

namespace SCG.Hardy
open scoped Classical
noncomputable section
open F
namespace Native

open Estimate Initial

variable {P f g : ℕ → ℕ}

theorem append_elem (a : Estimate.Short f) (b : Elementary g) :
    Estimate.Short (fun n => g (f n)) := by
  obtain ⟨h,p,t⟩ := a
  obtain ⟨i,r⟩ := b
  exact ⟨_,p.add (Degree.const _ i),fun n =>
    (r _).trans ((tower.rise _ (t n)).trans_eq (tower.compose ..))⟩

theorem constant_two (c : ℕ) : Elementary (repeatFrom (pulse 2) c) := by
  induction c with
  | zero => exact Elementary.var
  | succ c ih => exact ih.comp two_elementary

theorem first_degree : Degree 1 firstCost :=
  (((Degree.var 1 (by decide)).add (Degree.const 1 1)).left 4).add (Degree.const 1 2)

theorem bounded_clique : ∃ P, FasterFree P ∧ Estimate.Short P := by
  obtain ⟨P,_,w,c,h⟩ := Initial.second
  have v := Estimate.threshold
  have r := Estimate.surface
  have e := ((Estimate.Short.const c).add v).add r
  refine ⟨P,w,(append_elem e (constant_two c)).of_le fun n => ?_⟩
  exact h _ (by omega) n (by omega) (by omega)

def height (d n : ℕ) := d*(n+1)^16

theorem height_degree (d : ℕ) : Degree 16 (height d) := ⟨d,fun _ => le_rfl⟩

theorem height_mono (d : ℕ) : Monotone (height d) :=
  fun _ _ h => Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

theorem bound_power (a : Estimate.Short f) :
    ∃ d, ∀ n, f n ≤ tower (height d n) n := by
  obtain ⟨p,⟨d,t⟩,h⟩ := a
  exact ⟨d,fun n => (h n).trans (tower.height (t n) n)⟩

theorem from_power (h : FasterFree P) (a : Estimate.Short P) :
    ∃ W, Estimate.Short W ∧ ∀ n m, W n ≤ m →
      ∀ t, Multi (n+1) t → n+t.length < endpoint m := by
  obtain ⟨d,b⟩ := bound_power a
  let Q n := tower (height d n) n
  have r : FasterFree Q := by
    obtain ⟨i,t⟩ := h
    exact ⟨i,fun p => Tiered.join (t p) (b p) le_rfl⟩
  have mono : Monotone Q := fun _ _ u =>
    (tower.rise _ u).trans (tower.height (height_mono d u) _)
  obtain ⟨c,w⟩ := via_flexible (r.flex mono)
  have s : Estimate.Short Q := ⟨_,height_degree d,fun _ => le_rfl⟩
  have y := (Estimate.Short.const 3).mul (s.comp first_degree)
  refine ⟨_,(y.add (Estimate.Short.const c)).add Estimate.Short.var,fun n m u => w n m ?_ ?_⟩
  · exact (Nat.le_add_right ..).trans u
  · exact (Nat.le_add_left ..).trans u

theorem height_bound :
    ∃ d, ∀ n m, tower (height d n) n ≤ m →
      ∀ t, Multi (n+1) t → n+t.length < endpoint m := by
  obtain ⟨P,h,e⟩ := bounded_clique
  obtain ⟨f,b,u⟩ := from_power h e
  obtain ⟨d,w⟩ := bound_power b
  exact ⟨d,fun n m l => u n m ((w n).trans l)⟩

theorem polynomial_bound :
    ∃ d, ∀ n m, pulse 3 (height d n) ≤ m →
      ∀ t, Multi (n+1) t → n+t.length < endpoint m := by
  obtain ⟨P,h,e⟩ := bounded_clique
  obtain ⟨f,b,u⟩ := from_power h e
  obtain ⟨p,⟨d,r⟩,w⟩ := b.pulse_bound
  exact ⟨d,fun n m l => u n m ((w n).trans ((pulse.mono 3 (r n)).trans l))⟩

#print axioms bounded_clique
#print axioms height_bound
#print axioms polynomial_bound

end Native
end
end SCG.Hardy
