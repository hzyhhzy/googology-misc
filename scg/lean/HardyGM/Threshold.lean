import HardyGM.Tower
import HardyGM.Sigma
import HardyGM.VModel
import GraphMinor.GM17.Section13Proved

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor
variable {V : BoundFn} {a b v e t p φ μ ψ κ τ χ δ : ℕ → ℕ}
open Tame (const)

open GraphMinor.GM17

theorem GoodV.stage131 (u : GoodV V) (hv : Tame v) (he : Tame e) :
    Small (fun n => theorem_13_1_bound V (v n) (e n)) := by
  have g := u.stage31 (hv.add ((const 2).mul he)) ((const 3).mul he)
  have p := g.right.left.entry.add (const 1)
  have d := (const 3).max (((const 2).mul p).add (const 2))
  have z := g.right.right.left
  have t := g.right.right.right.entry.max ((z.entry.add d).add (const 1))
  exact (Small.of_nat p).pair (g.left.pair (z.pair (Small.of_nat t)))

theorem sigma_tame (hp : Tame p) (hh : Tame t) (hz : Tame v) :
    Small (fun n => theorem_13_3_bound sigmaCost (p n) (t n) (v n)) := by
  simp only [sigma_formula]
  have d := ((const 2).mul hp).add (const 7)
  have z := hz.add (hh.mul d)
  have r := ((const 3).max (((const 2).mul hp).add (const 2))).add (const 1)
  exact (Small.of_nat ((z.add d).add r)).pair (Small.of_nat z)

theorem GoodV.stage134 (u : GoodV V) (hv : Tame v) (he : Tame e) :
    Small (fun n => theorem_13_4_bound V sigmaCost (v n) (e n)) := by
  have g := u.stage131 hv he
  have p := g.left.entry.max (const 1)
  have q := ((const 6).mul (draw he)).add g.right.left.entry
  have d := ((q.pow (const 2)).mul p).add (g.right.left.entry.mul p)
  have z := sigma_tame p d g.right.right.left.entry
  have t := g.right.right.right.entry.max z.left.entry
  exact (Small.of_nat p).pair ((Small.of_nat q).pair (z.right.pair (Small.of_nat t)))

def wrapThreshold (v : ℕ) (x : Quad) : ℕ :=
  let p := x.1
  let z := x.2.2.1
  let θ := x.2.2.2
  max (3*(v+θ+4*p+z+10)) (z+6*p+9)

def gradeCount (e : ℕ) (x : Quad) : ℕ :=
  let L := GM20.Draw.drawBound e
  let p := x.1
  let q := x.2.1
  L*L*(q+1)*(p+1)^q

theorem wrap_tame (hv : Tame v) {x : ℕ → Quad} (hx : Small x) :
    Tame (fun n => wrapThreshold (v n) (x n)) := by
  have p := hx.left.entry
  have z := hx.right.right.left.entry
  have t := hx.right.right.right.entry
  have d := (((hv.add t).add ((const 4).mul p)).add z).add (const 10)
  exact ((const 3).mul d).max ((z.add ((const 6).mul p)).add (const 9))

theorem grade_tame (he : Tame e) {x : ℕ → Quad} (hx : Small x) :
    Tame (fun n => gradeCount (e n) (x n)) := by
  have p := hx.left.entry
  have q := hx.right.left.entry
  have d := draw he
  exact ((d.mul d).mul (q.add (const 1))).mul ((p.add (const 1)).pow q)

def cliqueSize (p : ℕ) := Graph.lineLimit p
def edgeCeiling (p : ℕ) := cliqueSize p * cliqueSize p
def portrayalAt (p : ℕ) :=
  theorem_13_4_bound GM07.vModelExplicit sigmaCost (cliqueSize p) (edgeCeiling p)

def shellThreshold (p : ℕ) := wrapThreshold (cliqueSize p) (portrayalAt p)
def shellCount (p : ℕ) := gradeCount (edgeCeiling p) (portrayalAt p)

theorem size_tame : Tame cliqueSize := line_poly.elem.tame
theorem edge_tame : Tame edgeCeiling := size_tame.mul size_tame
theorem portrayal_tame : Small portrayalAt := GoodV.stage134 v_low.tame size_tame edge_tame
theorem shellThreshold_tame : Tame shellThreshold := wrap_tame size_tame portrayal_tame
theorem shellCount_tame : Tame shellCount := grade_tame edge_tame portrayal_tame

#print axioms shellThreshold_tame
#print axioms shellCount_tame
end Rates

end
end SCG.Hardy
