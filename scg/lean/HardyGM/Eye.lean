import HardyGM.Control

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor
variable {V : BoundFn} {a b v e t p φ μ ψ κ τ χ δ : ℕ → ℕ}
open Tame (const)

open GM16
abbrev Triple := ℕ × ℕ × ℕ
abbrev Quad := ℕ × ℕ × ℕ × ℕ
abbrev Five := ℕ × ℕ × ℕ × ℕ × ℕ

theorem eye_step {x : ℕ → Triple}
    (hf : Tame φ) (hm : Tame μ) (hx : Small x) :
    Small (fun n => properEyeIndStep (φ n) (μ n) (x n)) := by
  have t := (const 2).mul ((hx.right.right.entry.add ((const 3).mul hm)).add (const 8))
  have i := (const 4).add (hm.div (fun _ => 2))
  have j := (const 6).add (t.div (fun _ => 2))
  have a := (hf.sub (fun _ => 1)).mul ((((const 2).mul i).add j).sub (fun _ => 7))
  have b := ((const 2).mul a).add (const 8)
  have u := (((const 3).mul a).add (const 9)).max hx.left.entry
  have l := ((const 20).mul b).max (const 4)
  have q := ((const 100).mul b).max ((((const 4).mul l).add hm).add (const 2))
  exact (Small.of_nat u).pair ((Small.of_nat l).pair (Small.of_nat q))

theorem arrangement (hk : Tame κ) (hf : Tame φ) (hm : Tame μ) :
    Small (fun n => properArrangementBound (κ n) (φ n) (μ n)) := by
  have w := (const 2).mul (hm.add (const 6))
  have u := hf.max (const 8)
  have top := u.max ((((const 4).mul (const 4)).add w).add (const 2))
  have init := (Small.fixed (0:ℕ)).pair ((Small.fixed (4:ℕ)).pair (Small.of_nat top))
  have h := Small.iterState
    (fun n => properEyeIndStep (max (φ n) 8) (2*(μ n+6))) init (hk.add (const 1))
    (fun p _ hp hx => eye_step (u.comp hp) (w.comp hp) hx)
  have z := h.right.right.entry.max ((((const 4).mul h.right.left.entry).add w).add (const 2))
  exact (Small.of_nat z).pair (h.right.left.pair h.left)

theorem GoodV.stage72 (u : GoodV V) (ha : Tame a) (hb : Tame b)
    (hp : Tame p) (hf : Tame φ) (hm : Tame μ) :
    Small (fun n => theorem_7_2_bound V (a n) (b n) (p n) (φ n) (μ n)) := by
  have w := hp.max (const 4)
  have c := eyeCard w
  have z := arrangement c (hf.max (u.eyes ha hb w)) hm
  have g := (z.right.left.entry.add hm).add (const 2)
  have t := (z.left.entry.max w).max (((const 4).mul g).add (const 3))
  exact (Small.of_nat c).pair ((Small.of_nat g).pair
    (z.right.right.pair (Small.of_nat t)))

#print axioms arrangement
#print axioms GoodV.stage72
end Rates

end
end SCG.Hardy
