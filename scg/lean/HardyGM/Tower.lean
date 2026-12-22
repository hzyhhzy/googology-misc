import HardyGM.Hairs

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor
variable {V : BoundFn} {a b v e t p φ μ ψ κ τ χ δ : ℕ → ℕ}
open Tame (const)

open GM16

theorem GoodV.hornStep (u : GoodV V) (ha : Tame a) (hb : Tame b) (hp : Tame p)
    (hf : Tame φ) (hm : Tame μ) (m : ℕ → ℕ) {x : ℕ → Five} (hx : Small x) :
    Small (fun n => theorem_4_1_step V (a n) (b n) (p n) (φ n) (μ n) (m n) (x n)) :=
  merge hx (u.stage51 ha hb hp hx.left.entry (hm.sub (fun n => m n+1))
    hf hx.right.right.right.right.entry)

theorem GoodV.stage41 (u : GoodV V) (ha : Tame a) (hb : Tame b) (hp : Tame p)
    (hf : Tame φ) :
    Small (fun n => theorem_4_1_bound V (a n) (b n) (p n) (φ n)) := by
  have d := TamePairCount p hp
  have g := (const 2).mul (u.connections ha hb hp)
  have z := Small.fixed (0:ℕ)
  have r := ((const 4).mul hp).mul (hp.sub (fun _ => 1))
  have i := (Small.of_nat r).pair (z.pair (z.pair (z.pair (Small.of_nat g))))
  have t := Small.recState (fun n =>
      theorem_4_1_step V (a n) (b n) (p n) (φ n) (p n*(p n-1)/2))
    i d (fun _ m _ j _ hx =>
      u.hornStep (ha.comp j) (hb.comp j) (hp.comp j) (hf.comp j) (d.comp j) m hx)
  exact t.right

theorem wallCap (h : Tame t) : Tame (fun n => theorem_4_2_bound (t n)) := by
  have k := (const 2).mul (h.add (const 2))
  have r := ((const 2).mul k).add (const 1)
  have pw := (r.pow (const 4)).mul (((const 2).mul r).sub (fun _ => 1))
  exact (((const 20).pow pw).add k).add k

theorem draw (h : Tame e) : Tame (fun n => GM20.Draw.drawBound (e n)) :=
  (const 2).max (h.mul (((const 2).mul h).sub (fun _ => 1)))

theorem len (h : Tame e) : Tame (fun n => towerLen (e n)) := by
  have d := (((const 3).mul (draw h)).add (const 2)).add (const 1)
  exact d.mul d

theorem clique (hv : Tame v) (he : Tame e) :
    Tame (fun n => GM12.gm16_theorem42_bound (v n) (e n)) :=
  (hv.add ((const 2).mul he)).add (const 1)

theorem GoodV.towerStep (u : GoodV V) (hv : Tame v) (he : Tame e)
    (m : ℕ → ℕ) {x : ℕ → Quad} (hx : Small x) :
    Small (fun n => theorem_3_1_towerStep V (v n) (e n) (m n) (x n)) := by
  let r n := towerN (e n)
  let i n := towerLen (e n) - (m n+1)
  have h : Tame i := (len he).sub _
  have ha : Tame (fun n => towerA (r n) (i n)) :=
    (h.mod (fun n => r n+1)).min (fun n => i n / (r n+1) / 2)
  have hb : Tame (fun n => towerB (r n) (i n)) :=
    (h.div (fun n => r n+1)).sub (fun n => 2*towerA (r n) (i n))
  have g := u.stage41 ha hb (clique hv he) (hx.right.right.right.entry.add (const 1))
  have d := u.control ha hb hv he
  have a := Small.of_nat (hx.left.entry.max g.left.entry)
  have b := Small.of_nat (hx.right.left.entry.max g.right.left.entry)
  have c := Small.of_nat (hx.right.right.left.entry.max g.right.right.left.entry)
  have z := Small.of_nat (hx.right.right.right.entry.max (d.max g.right.right.right.entry))
  exact a.pair (b.pair (c.pair z))

theorem GoodV.stage31 (u : GoodV V) (hv : Tame v) (he : Tame e) :
    Small (fun n => theorem_3_1_bound V (v n) (e n)) := by
  have g := Small.recState (fun n => theorem_3_1_towerStep V (v n) (e n))
    (Small.fixed ((0,0,0,1) : Quad)) (len he)
    (fun _ m _ j _ hx => u.towerStep (hv.comp j) (he.comp j) m hx)
  have t := Small.of_nat ((wallCap g.right.right.right.entry).max (clique hv he))
  exact g.left.pair (g.right.left.pair (g.right.right.left.pair t))

#print axioms GoodV.stage41
#print axioms GoodV.stage31
end Rates

end
end SCG.Hardy
