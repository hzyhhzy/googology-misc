import HardyGM.PowerEye

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Rates
namespace Estimate

open GraphMinor GraphMinor.GM16
variable {V : BoundFn} {a b v e t p φ μ ψ κ τ χ δ B : ℕ → ℕ}

theorem zeta (hc : Mild B χ) (hd : Mild B δ) (hf : Mild B φ) :
    Mild B (fun n => χ n + δ n ^ 2 * φ n ^ 2 / 2) :=
  hc.add (((hd.pow (Elementary.const 2)).mul (hf.pow (Elementary.const 2))).div (fun _ => 2))

theorem theta71 (hc : Mild B χ) (hd : Mild B δ) (hl : Mild B t) (hp : Mild B p)
    (hf : Mild B φ) (hg : Mild B ψ) :
    Mild B (fun n => theorem_7_1_theta (χ n) (δ n) (t n) (p n) (φ n) (ψ n)) := by
  have z := zeta hc hd hf
  have k := (((hd.pow (Elementary.const 2)).mul (hf.pow (Elementary.const 2))).div (fun _ => 2)).add (Mild.const B 1)
  have b := (Mild.const B 2).mul (((k.mul (hg.add (Mild.const B 6))).add (Mild.const B 1)).div (fun _ => 2))
  have g := ((Mild.const B 3).mul b).add (Mild.const B 3)
  have u := ((((Mild.const B 12).mul (hd.add (Mild.const B 3))).mul (b.add (Mild.const B 1))).add
    ((Mild.const B 4).mul hf)).add (Mild.const B 8)
  have l := (hp.add z).max (((Mild.const B 4).mul hg).add (Mild.const B 2))
  have r := (((l.add ((Mild.const B 4).mul hg)).add ((Mild.const B 10).mul hl)).add
    ((Mild.const B 3).mul z)).add (Mild.const B 31)
  exact (((hc.add u).add ((Mild.const B 3).mul g)).add
    ((((Mild.const B 4).mul g).add (Mild.const B 2)).mul hd)).add r

theorem stage61 (u : LowV V) (ha : Elementary a) (hb : Elementary b) (hp : Elementary p)
    (ht : Mild B τ) (hc : Mild B χ) (hd : Mild B δ) (hf : Mild B φ) (hg : Mild B ψ) :
    Soft B (fun n => theorem_6_1_bound V (a n) (b n) (p n) (τ n) (χ n) (δ n) (φ n) (ψ n)) := by
  have f := hf.max (Mild.const B 3)
  have g := hg.max (Mild.const B 3)
  have r := stage72 u ha hb hp f ((Mild.const B 2).mul g)
  have z := zeta hc hd f
  have s := (hd.add ht).add z
  have t := theta71 hc hd r.right.left.entry (r.right.right.right.entry.max (Mild.elem B hp)) f g
  exact (Soft.of_nat s).pair (r.left.pair (r.right.right.left.pair
    ((Soft.of_nat z).pair (Soft.of_nat t))))

theorem merge {x y : ℕ → Five} (hx : Soft B x) (hy : Soft B y) :
    Soft B (fun n => ((y n).1, max (x n).2.1 (y n).2.1, max (x n).2.2.1 (y n).2.2.1,
      max (x n).2.2.2.1 (y n).2.2.2.1, (y n).2.2.2.2)) := by
  have a := Soft.of_nat (hx.right.left.entry.max hy.right.left.entry)
  have b := Soft.of_nat (hx.right.right.left.entry.max hy.right.right.left.entry)
  have c := Soft.of_nat (hx.right.right.right.left.entry.max hy.right.right.right.left.entry)
  exact hy.left.pair (a.pair (b.pair (c.pair hy.right.right.right.right)))

theorem hairStep (u : LowV V) (ha : Elementary a) (hb : Elementary b) (hp : Elementary p)
    (hc : Mild B χ) (hf : Mild B φ) (hd : Mild B δ) (m : ℕ → ℕ)
    {x : ℕ → Five} (hx : Soft B x) :
    Soft B (fun n => theorem_5_1_step V (a n) (b n) (p n) (χ n) (φ n) (δ n) (m n) (x n)) :=
  merge hx (stage61 u ha hb hp hx.left.entry hc (hd.sub (fun n => m n+1))
    hf hx.right.right.right.right.entry)

def run51 (V : BoundFn) (a b p τ χ φ ψ i : ℕ) : Five :=
  Nat.rec (motive := fun _ => Five) (τ+1,0,0,0,theorem_6_3_theta V a b p ψ)
    (theorem_5_1_step V a b p χ φ (theorem_6_3_delta p τ)) i

theorem stage51 (u : LowV V) (ha : Elementary a) (hb : Elementary b) (hp : Elementary p)
    (ht : Elementary τ) (hc : Mild B χ) (hf : Mild B φ) (hg : Mild B ψ) :
    Soft B (fun n => theorem_5_1_bound V (a n) (b n) (p n) (τ n) (χ n) (φ n) (ψ n)) := by
  have d : Elementary (fun n => theorem_6_3_delta (p n) (τ n)) :=
    ((Elementary.const 2).mul ((pairCount p hp).pow (Elementary.const 2))).mul
      ((ht.max (Elementary.const 2)).pow (Elementary.const 2))
  have g := ((Mild.const B 5).mul (hg.max ((Mild.const B 3).max
      (Mild.elem B (connections u ha hb hp))))).add (Mild.const B 34)
  have z := Soft.fixed B (0:ℕ)
  have r := Mild.elem B (ht.add (Elementary.const 1))
  have init := (Soft.of_nat r).pair (z.pair (z.pair (z.pair (Soft.of_nat g))))
  let q n := run51 V (a n) (b n) (p n) (τ n) (χ n) (φ n) (ψ n)
  refine Soft.loop q init d ?_
  intro i _
  let s n := q n (i n)
  exact hairStep u ha hb hp (hc.lift s) (hf.lift s) (Mild.elem _ d) i (Soft.state B s)

/-- The counter that sets the next loop length is independent of the
much larger fifth coordinate. It increases by at most a fixed polynomial
in the parameters of this invocation. -/
theorem counter_estimate (V : BoundFn) (a b p τ χ φ ψ i : ℕ) :
    let δ := theorem_6_3_delta p τ
    (run51 V a b p τ χ φ ψ i).1 ≤ τ+1+i*(δ+(χ+δ^2*(max φ 3)^2/2)) := by
  let δ := theorem_6_3_delta p τ
  induction i with
  | zero => simp [run51]
  | succ i ih =>
    let t := run51 V a b p τ χ φ ψ i
    change (δ-(i+1))+t.1+(χ+(δ-(i+1))^2*(max φ 3)^2/2) ≤
      τ+1+(i+1)*(δ+(χ+δ^2*(max φ 3)^2/2))
    have v := Nat.div_le_div_right (c := 2) (Nat.mul_le_mul_right ((max φ 3)^2)
      (Nat.pow_le_pow_left (Nat.sub_le δ (i+1)) 2))
    change t.1 ≤ τ+1+i*(δ+(χ+δ^2*(max φ 3)^2/2)) at ih
    rw [Nat.succ_mul]
    omega

theorem stage51_counter (V : BoundFn) (a b ψ : ℕ → ℕ)
    (hp : Mild B p) (ht : Mild B τ) (hc : Mild B χ) (hf : Mild B φ) :
    Mild B (fun n => (theorem_5_1_bound V (a n) (b n) (p n) (τ n) (χ n) (φ n) (ψ n)).1) := by
  have r := (hp.mul (hp.sub (fun _ => 1))).div (fun _ => 2)
  have d : Mild B (fun n => theorem_6_3_delta (p n) (τ n)) :=
    ((Mild.const B 2).mul (r.pow (Elementary.const 2))).mul
      ((ht.max (Mild.const B 2)).pow (Elementary.const 2))
  have z := zeta hc d (hf.max (Mild.const B 3))
  exact ((ht.add (Mild.const B 1)).add (d.mul (d.add z))).of_le
    (fun n => counter_estimate V (a n) (b n) (p n) (τ n) (χ n) (φ n) (ψ n)
      (theorem_6_3_delta (p n) (τ n)))

#print axioms stage51
#print axioms stage51_counter

end Estimate
end
end SCG.Hardy
