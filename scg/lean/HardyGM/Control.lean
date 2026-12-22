import HardyGM.Discs
import GraphMinor.GM16.InductionsProved

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor
variable {V : BoundFn} {a b v e t p φ μ ψ κ τ χ δ : ℕ → ℕ}
open Tame (const)

theorem GoodV.control (u : GoodV V) (ha : Tame a) (hb : Tame b) (hv : Tame v) (he : Tame e) :
    Tame (fun n => GM12.theorem_4_3_bound V (a n) (b n) (v n) (e n)) := by
  have w := (((const 4).mul hv).add ((const 4).mul he)).add (const 1)
  refine Tame.sup (F := fun n t =>
    let k := GM12.feasibleControlBound V (a n) (b n) (3*v n+e n) t
    max k (5+t*(k+7))) w ?_
  intro t ht
  have k := (u.discs ha hb ht ((const 2).mul ht)).max
    ((const 2).mul (((const 3).mul hv).add he))
  exact k.max ((const 5).add (ht.mul (k.add (const 7))))

theorem TamePairCount (p : ℕ → ℕ) (h : Tame p) :
    Tame (fun n => p n*(p n-1)/2) :=
  (h.mul (h.sub (fun _ => 1))).div (fun _ => 2)

theorem GoodV.connections (u : GoodV V) (ha : Tame a) (hb : Tame b) (hp : Tame p) :
    Tame (fun n => GM12.theorem_4_4_bound V (a n) (b n) (p n)) := by
  have r := (const 2).mul (TamePairCount p hp)
  have l := ((u.discs ha hb r r).max ((const 2).mul hp)).add (const 2)
  exact l.max (u.control ha hb (const 2) (const 1))

theorem eyeCard (hp : Tame p) :
    Tame (fun n => GM12.theorem_4_5_kBound (p n)) :=
  (TamePairCount _ (hp.max (const 4))).pow (const 2)

theorem GoodV.eyes (u : GoodV V) (ha : Tame a) (hb : Tame b) (hp : Tame p) :
    Tame (fun n => GM12.theorem_4_5_NBound V (a n) (b n) (p n)) := by
  have r := eyeCard hp
  have j := ((const 2).mul ((hp.max (const 4)).add ((const 2).mul r))).add (const 3)
  refine Tame.max ?_ j
  exact Tame.sup (F := fun n t => GM12.theorem_3_2_bound V (a n) (b n) t (4*t))
    (r.add (const 1)) (fun _ h => u.discs ha hb h ((const 4).mul h))

#print axioms GoodV.control
#print axioms GoodV.connections
#print axioms GoodV.eyes
end Rates

end
end SCG.Hardy
