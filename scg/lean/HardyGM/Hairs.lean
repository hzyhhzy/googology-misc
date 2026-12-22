import HardyGM.Eye

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor
variable {V : BoundFn} {a b v e t p φ μ ψ κ τ χ δ : ℕ → ℕ}
open Tame (const)

open GM16

theorem zeta (hc : Tame χ) (hd : Tame δ) (hf : Tame φ) :
    Tame (fun n => χ n + δ n ^ 2 * φ n ^ 2 / 2) :=
  hc.add (((hd.pow (const 2)).mul (hf.pow (const 2))).div (fun _ => 2))

theorem theta71 (hc : Tame χ) (hd : Tame δ) (hl : Tame t) (hp : Tame p)
    (hf : Tame φ) (hg : Tame ψ) :
    Tame (fun n => theorem_7_1_theta (χ n) (δ n) (t n) (p n) (φ n) (ψ n)) := by
  have z := zeta hc hd hf
  have k := (((hd.pow (const 2)).mul (hf.pow (const 2))).div (fun _ => 2)).add (const 1)
  have b := (const 2).mul (((k.mul (hg.add (const 6))).add (const 1)).div (fun _ => 2))
  have g := ((const 3).mul b).add (const 3)
  have u := ((((const 12).mul (hd.add (const 3))).mul (b.add (const 1))).add
    ((const 4).mul hf)).add (const 8)
  have l := (hp.add z).max (((const 4).mul hg).add (const 2))
  have r := (((l.add ((const 4).mul hg)).add ((const 10).mul hl)).add
    ((const 3).mul z)).add (const 31)
  exact (((hc.add u).add ((const 3).mul g)).add
    ((((const 4).mul g).add (const 2)).mul hd)).add r

theorem GoodV.stage61 (u : GoodV V) (ha : Tame a) (hb : Tame b) (hp : Tame p)
    (ht : Tame τ) (hc : Tame χ) (hd : Tame δ) (hf : Tame φ) (hg : Tame ψ) :
    Small (fun n => theorem_6_1_bound V (a n) (b n) (p n) (τ n) (χ n) (δ n) (φ n) (ψ n)) := by
  have f := hf.max (const 3)
  have g := hg.max (const 3)
  have r := u.stage72 ha hb hp f ((const 2).mul g)
  have z := zeta hc hd f
  have s := (hd.add ht).add z
  have t := theta71 hc hd r.right.left.entry (r.right.right.right.entry.max hp) f g
  exact (Small.of_nat s).pair (r.left.pair (r.right.right.left.pair
    ((Small.of_nat z).pair (Small.of_nat t))))

theorem merge {x y : ℕ → Five} (hx : Small x) (hy : Small y) :
    Small (fun n => ((y n).1, max (x n).2.1 (y n).2.1, max (x n).2.2.1 (y n).2.2.1,
      max (x n).2.2.2.1 (y n).2.2.2.1, (y n).2.2.2.2)) := by
  have a := Small.of_nat (hx.right.left.entry.max hy.right.left.entry)
  have b := Small.of_nat (hx.right.right.left.entry.max hy.right.right.left.entry)
  have c := Small.of_nat (hx.right.right.right.left.entry.max hy.right.right.right.left.entry)
  exact hy.left.pair (a.pair (b.pair (c.pair hy.right.right.right.right)))

theorem GoodV.hairStep (u : GoodV V) (ha : Tame a) (hb : Tame b) (hp : Tame p)
    (hc : Tame χ) (hf : Tame φ) (hd : Tame δ) (m : ℕ → ℕ)
    {x : ℕ → Five} (hx : Small x) :
    Small (fun n => theorem_5_1_step V (a n) (b n) (p n) (χ n) (φ n) (δ n) (m n) (x n)) :=
  merge hx (u.stage61 ha hb hp hx.left.entry hc (hd.sub (fun n => m n+1))
    hf hx.right.right.right.right.entry)

theorem GoodV.stage51 (u : GoodV V) (ha : Tame a) (hb : Tame b) (hp : Tame p)
    (ht : Tame τ) (hc : Tame χ) (hf : Tame φ) (hg : Tame ψ) :
    Small (fun n => theorem_5_1_bound V (a n) (b n) (p n) (τ n) (χ n) (φ n) (ψ n)) := by
  have d : Tame (fun n => theorem_6_3_delta (p n) (τ n)) :=
    ((const 2).mul ((TamePairCount p hp).pow (const 2))).mul ((ht.max (const 2)).pow (const 2))
  have g := ((const 5).mul (hg.max ((const 3).max (u.connections ha hb hp)))).add (const 34)
  have z := Small.fixed (0:ℕ)
  have i := (Small.of_nat (ht.add (const 1))).pair (z.pair (z.pair (z.pair (Small.of_nat g))))
  exact Small.recState (fun n =>
      theorem_5_1_step V (a n) (b n) (p n) (χ n) (φ n) (theorem_6_3_delta (p n) (τ n)))
    i d (fun _ m _ j _ hx =>
      u.hairStep (ha.comp j) (hb.comp j) (hp.comp j) (hc.comp j) (hf.comp j) (d.comp j) m hx)

#print axioms GoodV.stage51
end Rates

end
end SCG.Hardy
