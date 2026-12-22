import HardyGM.Discs
import GraphMinor.GM07.ExplicitV

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor.GM07
open Elementary (const)

theorem w_max_low : LowV wMaxExplicit := by
  intro a b c k ha hb hc hk
  have q := ((const 2).mul ha).add hb
  have r := (q.add hc).sub (fun _ => 1)
  have d := ((const 2).mul r).add (const 1)
  refine Elementary.sup (F := fun n i =>
      wExplicit (a n) (b n) i (2*k n) (3*(2*a n+b n+c n-1))) d ?_
  intro i hi
  have t := (const 2).mul hk
  have p := (const 3).mul r
  have w := ((((const 2).mul p).add ((const 3).mul q)).add hi).add t
  exact (((const 2).mul t).mul ((const 3).pow w)).add t

theorem v_low : LowV vModelExplicit := by
  intro a b c k ha hb hc hk
  have t := (((const 2).mul ha).add hb).add hc
  have u := (const 2).mul hk
  have w := w_max_low ha hb hc hk
  have r := (((const 2).mul t).mul (hk.add w)).add u
  have g := (w.add ((const 2).mul r)).add (const 1)
  exact (((const 6).mul (t.sub (fun _ => 1))).mul g).add u

theorem paint_low : LowV (paintCost vModelExplicit) := v_low.painting

#print axioms v_low
#print axioms paint_low
end Rates

end
end SCG.Hardy
