import HardyGM.PowerOuter
import HardyGM.Shells

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Rates
namespace Estimate

open GraphMinor GraphMinor.GM16
variable {V : BoundFn} {a b v e t p φ μ ψ κ τ χ δ B : ℕ → ℕ}

open GraphMinor.GM17
open Short (const)

theorem stage131 (u : LowV V) (hv : Poly v) (he : Degree 4 e) :
    Brief (fun n => theorem_13_1_bound V (v n) (e n)) := by
  have g := stage31 u (hv.elem.add ((Elementary.const 2).mul he.elem)) (he.left 3)
  have p := g.right.left.entry.add (const 1)
  have d := (const 3).max (((const 2).mul p).add (const 2))
  have z := g.right.right.left
  have t := g.right.right.right.entry.max ((z.entry.add d).add (const 1))
  exact (Brief.of_nat p).pair (g.left.pair (z.pair (Brief.of_nat t)))

theorem sigma_short (hp : Short p) (hh : Short t) (hz : Short v) :
    Brief (fun n => theorem_13_3_bound sigmaCost (p n) (t n) (v n)) := by
  simp only [sigma_formula]
  have d := ((const 2).mul hp).add (const 7)
  have z := hz.add (hh.mul d)
  have r := ((const 3).max (((const 2).mul hp).add (const 2))).add (const 1)
  exact (Brief.of_nat ((z.add d).add r)).pair (Brief.of_nat z)

theorem stage134 (u : LowV V) (hv : Poly v) (he : Degree 4 e) :
    Brief (fun n => theorem_13_4_bound V sigmaCost (v n) (e n)) := by
  have g := stage131 u hv he
  have p := g.left.entry.max (const 1)
  have q := ((const 6).mul (Short.elem (draw he.elem))).add g.right.left.entry
  have d := ((q.pow (const 2)).mul p).add (g.right.left.entry.mul p)
  have z := sigma_short p d g.right.right.left.entry
  have t := g.right.right.right.entry.max z.left.entry
  exact (Brief.of_nat p).pair ((Brief.of_nat q).pair (z.right.pair (Brief.of_nat t)))

theorem wrap_short (hv : Short v) {x : ℕ → Quad} (hx : Brief x) :
    Short (fun n => wrapThreshold (v n) (x n)) := by
  have p := hx.left.entry
  have z := hx.right.right.left.entry
  have t := hx.right.right.right.entry
  have d := (((hv.add t).add ((const 4).mul p)).add z).add (const 10)
  exact ((const 3).mul d).max ((z.add ((const 6).mul p)).add (const 9))

theorem edge_poly : Degree 4 edgeCeiling := line_degree.mul line_degree
theorem portrait : Brief portrayalAt := stage134 v_low line_poly edge_poly
theorem threshold : Short shellThreshold :=
  wrap_short (Short.elem line_poly.elem) portrait
theorem surface : Short shellSurface :=
  ((Short.elem (draw edge_poly.elem)).add portrait.right.left.entry).add portrait.left.entry

/-- The structural input to the surface argument requires one finite
third-level function on a polynomially rescaled argument. -/
theorem envelope : ∃ p, Degree 16 p ∧ ∀ n,
    shellThreshold n ≤ pulse 3 (p n) ∧ shellSurface n ≤ pulse 3 (p n) := by
  obtain ⟨p,h,u⟩ := (threshold.max surface).pulse_bound
  exact ⟨p,h,fun n => max_le_iff.mp (u n)⟩

#print axioms threshold
#print axioms surface
#print axioms envelope

end Estimate
end
end SCG.Hardy
