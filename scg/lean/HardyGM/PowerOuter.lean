import HardyGM.PowerHorn
import HardyGM.PowerTower
import HardyGM.Tower

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Rates
namespace Estimate

open GraphMinor GraphMinor.GM16
variable {V : BoundFn} {a b v e t p φ μ ψ κ τ χ δ B : ℕ → ℕ}

open Rates.Size
variable {X Y : Type} [Rates.Size X] [Rates.Size Y]
def TinyState (s : ℕ → X) := Elementary (fun n => tupleSize (s n))

namespace TinyState
variable {s : ℕ → X} {t : ℕ → Y} {r : ℕ → X × Y} {k : ℕ → ℕ}

theorem fixed (x : X) : TinyState (fun _ => x) := Elementary.const (tupleSize x)

theorem pair (a : TinyState s) (b : TinyState t) : TinyState (fun n => (s n,t n)) := Elementary.max a b

theorem left (a : TinyState r) : TinyState (fun n => (r n).1) :=
  Elementary.of_le a (fun _ => le_max_left ..)

theorem right (a : TinyState r) : TinyState (fun n => (r n).2) :=
  Elementary.of_le a (fun _ => le_max_right ..)

theorem entry (a : TinyState k) : Elementary k := a

theorem comp (a : TinyState s) (b : Elementary k) : TinyState (fun n => s (k n)) := Elementary.comp a b

theorem of_nat (a : Elementary k) : TinyState k := a


end TinyState

open Elementary (const)

theorem draw (h : Elementary e) : Elementary (fun n => GM20.Draw.drawBound (e n)) :=
  (const 2).max (h.mul (((const 2).mul h).sub (fun _ => 1)))

theorem len (h : Elementary e) : Elementary (fun n => towerLen (e n)) := by
  have d := (((const 3).mul (draw h)).add (const 2)).add (const 1)
  exact d.mul d

theorem clique (hv : Elementary v) (he : Elementary e) :
    Elementary (fun n => GM12.gm16_theorem42_bound (v n) (e n)) :=
  (hv.add ((const 2).mul he)).add (const 1)

theorem towerStep (u : LowV V) (hv : Elementary v) (he : Elementary e)
    (m : ℕ → ℕ) {x : ℕ → Quad} (hx : TinyState x) :
    TinyState (fun n => theorem_3_1_towerStep V (v n) (e n) (m n) (x n)) := by
  let r n := towerN (e n)
  let i n := towerLen (e n) - (m n+1)
  have h : Elementary i := (len he).sub _
  have ha : Elementary (fun n => towerA (r n) (i n)) :=
    (h.mod (fun n => r n+1)).of_le (fun _ => min_le_left ..)
  have hb : Elementary (fun n => towerB (r n) (i n)) :=
    (h.div (fun n => r n+1)).sub (fun n => 2*towerA (r n) (i n))
  have g : TinyState (fun n => theorem_4_1_bound V (towerA (r n) (i n))
      (towerB (r n) (i n)) (GM12.gm16_theorem42_bound (v n) (e n))
      ((x n).2.2.2+1)) := stage41 u ha hb (clique hv he) (hx.right.right.right.entry.add (const 1))
  have d := control u ha hb hv he
  have a := TinyState.of_nat (hx.left.entry.max g.left.entry)
  have b := TinyState.of_nat (hx.right.left.entry.max g.right.left.entry)
  have c := TinyState.of_nat (hx.right.right.left.entry.max g.right.right.left.entry)
  have z := TinyState.of_nat (hx.right.right.right.entry.max (d.max g.right.right.right.entry))
  exact a.pair (b.pair (c.pair z))

theorem wallCap (h : Short t) : Short (fun n => theorem_4_2_bound (t n)) := by
  have k := (Short.const 2).mul (h.add (Short.const 2))
  have r := ((Short.const 2).mul k).add (Short.const 1)
  have pw := (r.pow (Short.const 4)).mul (((Short.const 2).mul r).sub (fun _ => 1))
  exact (((Short.const 20).pow pw).add k).add k

set_option maxHeartbeats 1300000 in
theorem len_bound (h : Degree 4 e) : ∃ r, Degree 16 r ∧ ∀ n, towerLen (e n) ≤ r n := by
  have r : Degree 8 (fun n => e n*(2*e n)) := h.mul (h.left 2)
  have f := (Degree.const 8 2).add r
  have d := ((f.left 3).add (Degree.const 8 2)).add (Degree.const 8 1)
  refine ⟨_,d.mul d,fun n => ?_⟩
  have l : GM20.Draw.drawBound (e n) ≤ 2+e n*(2*e n) :=
    max_le (Nat.le_add_right ..) ((Nat.mul_le_mul_left (e n)
      (Nat.sub_le (2*e n) 1)).trans (Nat.le_add_left ..))
  have w := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 l) 2) 1
  exact Nat.mul_le_mul w w

theorem stage31 (u : LowV V) (hv : Elementary v) (he : Degree 4 e) :
    Brief (fun n => theorem_3_1_bound V (v n) (e n)) := by
  obtain ⟨p,c,r⟩ := len_bound he
  have g := Brief.recState ((0,0,0,1) : Quad)
    (fun n => theorem_3_1_towerStep V (v n) (e n)) r c
    (fun a m x j _ hx => towerStep u (hv.comp j) (he.elem.comp j) m (x := x) hx)
  have t := Brief.of_nat ((wallCap g.right.right.right.entry).max
    (Short.elem (clique hv he.elem)))
  exact g.left.pair (g.right.left.pair (g.right.right.left.pair t))

#print axioms towerStep
#print axioms stage31

end Estimate
end
end SCG.Hardy
