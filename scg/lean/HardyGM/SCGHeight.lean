import HardyQuartic

namespace SCG.Hardy
open scoped Classical
noncomputable section
namespace Explicit

/-- A tower estimate with the numerical height retained. -/
structure Stack (i : ℕ) (f : ℕ → ℕ) : Prop where
  bound : ∀ n, f n ≤ tower i n
namespace Stack
variable {i j : ℕ} {f g : ℕ → ℕ}

theorem var : Stack 0 (fun n => n) := ⟨fun _ => le_rfl⟩
theorem const (c : ℕ) : Stack c (fun _ => c) := ⟨fun _ => tower.le_at ..⟩
theorem of_le (h : Stack i f) (p : ∀ n, g n ≤ f n) : Stack i g :=
  ⟨fun n => (p n).trans (h.bound n)⟩

theorem exp (h : Stack i f) : Stack (i+1) (fun n => 2^(f n)) :=
  ⟨fun n => Nat.pow_le_pow_right Nat.zero_lt_two (h.bound n)⟩

theorem add (hi : Stack i f) (hj : Stack j g) :
    Stack (max i j+2) (fun n => f n+g n) := by
  constructor
  let k := max i j
  intro n
  let v := tower k n
  have u : f n ≤ v := (hi.bound n).trans (tower.height (le_max_left _ _) _)
  have w : g n ≤ v := (hj.bound n).trans (tower.height (le_max_right _ _) _)
  have e : v < 2^v := Nat.lt_two_pow_self
  refine (show f n + g n ≤ 2^(v+1) from ?_).trans (Nat.pow_le_pow_right Nat.zero_lt_two e)
  rw [Nat.pow_succ]
  omega

theorem mul (h : Stack i f) (h' : Stack j g) :
    Stack (max i j+3) (fun n => f n*g n) := by
  refine (h.add h').exp.of_le fun n => ?_
  rw [Nat.pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le

theorem pow (h : Stack i f) (h' : Stack j g) :
    Stack (max i j+4) (fun n => f n^g n) := by
  refine (h.mul h').exp.of_le fun n => ?_
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem comp (hi : Stack i f) (hj : Stack j g) :
    Stack (j+i) (fun n => f (g n)) :=
  ⟨fun n => (hi.bound _).trans ((tower.rise i (hj.bound n)).trans_eq (tower.compose ..))⟩

end Stack

open Stack

set_option maxRecDepth 4000
set_option maxHeartbeats 700000

theorem area_elem : Stack 40 area := by
  have ml := ((const 3).mul var).add (const 6)
  have gr := ml.mul ml
  have cap := (const 3).mul gr
  have ex := gr.add (const 6)
  have d := (((var.mul var).mul (const 4)).add cap).add ex
  have w := (const 2).mul (((const 2).mul d).add (const 1))
  have s := (const 2).mul (w.mul ((ex.add cap).add (const 1)))
  exact ((s.mul s).mul (const 4)).add cap

theorem room_elem : Stack 113 room := by
  have x := ((const 2).mul var).add (const 1)
  have y := ((const 3).mul var).add (const 8)
  have e := (const 64).add ((const 2).mul ((var.add (const 9)).add (x.mul y)))
  have f := e.add (const 1)
  have p := ((const 5).pow x).mul (area_elem.comp e)
  have c := (((f.mul (const 2)).mul (f.pow e))).mul (area_elem.comp e)
  exact (p.add c).add y


theorem volume_elem : Stack 124 volume :=
  let a := room_elem.add (Stack.const 1)
  a.pow ((Stack.var.mul a).add (Stack.const 1))

theorem space_elem : Stack 135 space :=
  let a : Stack 130 netSize := (volume_elem.add (Stack.const 1)).pow Stack.var
  (a.mul (volume_elem.mul room_elem)).add (a.mul (Stack.const 2))

theorem pace_elem : Stack 18 pace :=
  (((Stack.const 3).mul Stack.var).add (Stack.const 12)).pow
    (Stack.var.add (Stack.const 1))

theorem charge_elem : Stack 153 charge := space_elem.comp pace_elem

#print axioms charge_elem

end Explicit
end
end SCG.Hardy
