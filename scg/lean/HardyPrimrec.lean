import HardyTame
import Mathlib.Computability.Primrec.Basic

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Tame

variable {f g : ℕ → ℕ}

def pairCap (x y : ℕ) := x*x+x+y*y+y

theorem pair_le {a b x y : ℕ} (u : a ≤ x) (v : b ≤ y) : Nat.pair a b ≤ pairCap x y := by
  have i := Nat.mul_le_mul u u
  have j := Nat.mul_le_mul v v
  unfold Nat.pair pairCap
  split <;> omega

theorem pairBound (a : Tame f) (b : Tame g) : Tame (fun n => pairCap (f n) (g n)) :=
  (((a.mul a).add a).add (b.mul b)).add b

theorem pair (a : Tame f) (b : Tame g) : Tame (fun n => Nat.pair (f n) (g n)) :=
  (pairBound a b).of_le fun _ => pair_le le_rfl le_rfl

theorem prec (a : Tame f) (b : Tame g) :
    Tame (Nat.unpaired fun z n => Nat.rec (motive := fun _ => ℕ) (f z)
      (fun i y => g (Nat.pair z (Nat.pair i y))) n) := by
  obtain ⟨k,w⟩ := b
  let start n := f (Nat.unpair n).1
  let step n i y := g (Nat.pair (Nat.unpair n).1 (Nat.pair i y))
  have u : Tame start := a.comp (var.of_le Nat.unpair_left_le)
  have v := (phase k).comp (var.pairBound (var.pairBound var))
  refine recBound id start step u (var.of_le Nat.unpair_right_le) v ?_
  intro n i y m p q r
  exact (w _).trans (pulse.mono k (Nat.succ_le_succ
    (pair_le ((Nat.unpair_left_le _).trans p) (pair_le q r))))

theorem of_primrec (h : Nat.Primrec f) : Tame f := by
  induction h with
  | zero => exact const 0
  | succ => exact var.add (const 1)
  | left => exact var.of_le Nat.unpair_left_le
  | right => exact var.of_le Nat.unpair_right_le
  | pair _ _ h k => exact h.pair k
  | comp _ _ h k => exact h.comp k
  | prec _ _ h k => exact h.prec k

end Tame
#print axioms Tame.of_primrec

end
end SCG.Hardy
