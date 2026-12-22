import HardyGM.PowerIteration
import HardyGM.Eye

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Rates
namespace Estimate

open GraphMinor GraphMinor.GM16
variable {V : BoundFn} {a b v e t p φ μ ψ κ τ χ δ B : ℕ → ℕ}

open Elementary (const)

theorem control (u : LowV V) (ha : Elementary a) (hb : Elementary b) (hv : Elementary v) (he : Elementary e) :
    Elementary (fun n => GM12.theorem_4_3_bound V (a n) (b n) (v n) (e n)) := by
  have w := (((const 4).mul hv).add ((const 4).mul he)).add (const 1)
  refine Elementary.sup (F := fun n t =>
    let k := GM12.feasibleControlBound V (a n) (b n) (3*v n+e n) t
    max k (5+t*(k+7))) w ?_
  intro t ht
  have k := (u.discs ha hb ht ((const 2).mul ht)).max
    ((const 2).mul (((const 3).mul hv).add he))
  exact k.max ((const 5).add (ht.mul (k.add (const 7))))

theorem pairCount (p : ℕ → ℕ) (h : Elementary p) :
    Elementary (fun n => p n*(p n-1)/2) :=
  (h.mul (h.sub (fun _ => 1))).div (fun _ => 2)

theorem connections (u : LowV V) (ha : Elementary a) (hb : Elementary b) (hp : Elementary p) :
    Elementary (fun n => GM12.theorem_4_4_bound V (a n) (b n) (p n)) := by
  have r := (const 2).mul (pairCount p hp)
  have l := ((u.discs ha hb r r).max ((const 2).mul hp)).add (const 2)
  exact l.max (control u ha hb (const 2) (const 1))

theorem eyeCard (hp : Elementary p) :
    Elementary (fun n => GM12.theorem_4_5_kBound (p n)) :=
  (pairCount _ (hp.max (const 4))).pow (const 2)

theorem eyes (u : LowV V) (ha : Elementary a) (hb : Elementary b) (hp : Elementary p) :
    Elementary (fun n => GM12.theorem_4_5_NBound V (a n) (b n) (p n)) := by
  have r := eyeCard hp
  have j := ((const 2).mul ((hp.max (const 4)).add ((const 2).mul r))).add (const 3)
  refine Elementary.max ?_ j
  exact Elementary.sup (F := fun n t => GM12.theorem_3_2_bound V (a n) (b n) t (4*t))
    (r.add (const 1)) (fun _ h => u.discs ha hb h ((const 4).mul h))

theorem eye_step {x : ℕ → Triple}
    (hf : Mild B φ) (hm : Mild B μ) (hx : Soft B x) :
    Soft B (fun n => properEyeIndStep (φ n) (μ n) (x n)) := by
  have t := (Mild.const B 2).mul ((hx.right.right.entry.add ((Mild.const B 3).mul hm)).add (Mild.const B 8))
  have i := (Mild.const B 4).add (hm.div (fun _ => 2))
  have j := (Mild.const B 6).add (t.div (fun _ => 2))
  have a := (hf.sub (fun _ => 1)).mul ((((Mild.const B 2).mul i).add j).sub (fun _ => 7))
  have b := ((Mild.const B 2).mul a).add (Mild.const B 8)
  have u := (((Mild.const B 3).mul a).add (Mild.const B 9)).max hx.left.entry
  have l := ((Mild.const B 20).mul b).max (Mild.const B 4)
  have q := ((Mild.const B 100).mul b).max ((((Mild.const B 4).mul l).add hm).add (Mild.const B 2))
  exact (Soft.of_nat u).pair ((Soft.of_nat l).pair (Soft.of_nat q))

theorem arrangement (hk : Elementary κ) (hf : Mild B φ) (hm : Mild B μ) :
    Soft B (fun n => properArrangementBound (κ n) (φ n) (μ n)) := by
  have w := (Mild.const B 2).mul (hm.add (Mild.const B 6))
  have u := hf.max (Mild.const B 8)
  have top := u.max ((((Mild.const B 4).mul (Mild.const B 4)).add w).add (Mild.const B 2))
  have init := (Soft.fixed B (0:ℕ)).pair ((Soft.fixed B (4:ℕ)).pair (Soft.of_nat top))
  let start n : Triple := (0,4,max (max (φ n) 8) (4*4 + 2*(μ n+6) + 2))
  let q (n i : ℕ) := (properEyeIndStep (max (φ n) 8) (2*(μ n+6)))^[i] (start n)
  have h : Soft B (fun n => q n (κ n+1)) := by
    apply Soft.loop q init (hk.add (Elementary.const 1))
    intro i _
    let x n := q n (i n)
    have st := Soft.state B x
    have t := eye_step (u.lift x) (w.lift x) st
    refine Mild.of_le t ?_
    intro n
    simp only [q,Function.iterate_succ_apply',x]
    exact le_rfl
  have z := h.right.right.entry.max ((((Mild.const B 4).mul h.right.left.entry).add w).add (Mild.const B 2))
  exact (Soft.of_nat z).pair (h.right.left.pair h.left)

theorem stage72 (u : LowV V) (ha : Elementary a) (hb : Elementary b)
    (hp : Elementary p) (hf : Mild B φ) (hm : Mild B μ) :
    Soft B (fun n => theorem_7_2_bound V (a n) (b n) (p n) (φ n) (μ n)) := by
  have w := hp.max (Elementary.const 4)
  have c := eyeCard w
  have z := arrangement c (hf.max (Mild.elem B (eyes u ha hb w))) hm
  have g := (z.right.left.entry.add hm).add (Mild.const B 2)
  have t := (z.left.entry.max (Mild.elem B w)).max (((Mild.const B 4).mul g).add (Mild.const B 3))
  exact (Soft.of_nat (Mild.elem B c)).pair ((Soft.of_nat g).pair
    (z.right.right.pair (Soft.of_nat t)))

#print axioms arrangement
#print axioms stage72

end Estimate
end
end SCG.Hardy
