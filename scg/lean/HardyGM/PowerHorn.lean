import HardyGM.PowerHair

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Rates
namespace Estimate

open GraphMinor GraphMinor.GM16
variable {V : BoundFn} {a b v e t p φ μ ψ κ τ χ δ B : ℕ → ℕ}

def run41 (V : BoundFn) (a b p φ i : ℕ) : Five :=
  Nat.rec (motive := fun _ => Five) (4*p*(p-1),0,0,0,theorem_5_5_bound V a b p)
    (theorem_4_1_step V a b p φ (p*(p-1)/2)) i

open Elementary (const)

theorem counter41 (V : BoundFn) (a b : ℕ → ℕ) (hp : Elementary p)
    (hf : Elementary φ) {i : ℕ → ℕ} (hi : Elementary i) :
    Elementary (fun n => (run41 V (a n) (b n) (p n) (φ n) (i n)).1) := by
  let q (n j : ℕ) := (run41 V (a n) (b n) (p n) (φ n) j).1
  have r := ((const 4).mul hp).mul (hp.sub (fun _ => 1))
  apply Mild.small _ (const 0)
  refine Mild.loop q (Mild.elem _ r) hi ?_
  intro j _
  let B n := max 0 (q n (j n))
  have e : Mild B (fun n => q n (j n)) := (Mild.base B).of_le (fun n => le_max_right ..)
  have w := (pairCount p hp).sub (fun n => j n+1)
  exact stage51_counter V a b
    (fun n => (run41 V (a n) (b n) (p n) (φ n) (j n)).2.2.2.2)
    (Mild.elem B hp) e (Mild.elem B w) (Mild.elem B hf)

open Rates.Size

/-- The complete three inner inductions of GM XVI still have elementary
growth. The first coordinate alone determines the number of hair steps. -/
theorem stage41 (u : LowV V) (ha : Elementary a) (hb : Elementary b)
    (hp : Elementary p) (hf : Elementary φ) :
    Elementary (fun n => tupleSize (theorem_4_1_bound V (a n) (b n) (p n) (φ n))) := by
  let q n := run41 V (a n) (b n) (p n) (φ n)
  let B (_ : ℕ) := 0
  have d := pairCount p hp
  have g := (const 2).mul (connections u ha hb hp)
  have z := Soft.fixed B (0:ℕ)
  have r := ((const 4).mul hp).mul (hp.sub (fun _ => 1))
  have init := (Soft.of_nat (Mild.elem B r)).pair
    (z.pair (z.pair (z.pair (Soft.of_nat (Mild.elem B g)))))
  have all : Soft B (fun n => q n (p n*(p n-1)/2)) := by
    refine Soft.loop q init d ?_
    intro i t
    let s n := q n (i n)
    let U := Soft.scope B s
    have st := Soft.state B s
    have ht := counter41 V a b hp hf (d.of_le t)
    have hc := d.sub (fun n => i n+1)
    exact merge st (stage51 u ha hb hp ht (Mild.elem U hc) (Mild.elem U hf)
      st.right.right.right.right.entry)
  exact Mild.small all.right (const 0)

#print axioms counter41
#print axioms stage41

end Estimate
end
end SCG.Hardy
