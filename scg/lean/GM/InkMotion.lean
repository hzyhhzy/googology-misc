import GM.Twist
import GM.Motion
import GM.CubicPatch

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open Set SCG.Graph
namespace Ink
variable {X Z : Set (CutNode p)} {n : ℕ}

open Spin

section
variable {V : Type} [Fintype V] {G : Graph V} {a : Set V}

theorem tr_ext {l m : Trace G a} (h : l.num = m.num) (g : ∀ k, l.prev k = m.prev k) :
    l = m := by
  cases l
  cases m
  congr
  exact funext g

theorem tr_id (l : Trace G a) : l.replace l.num = l := by
  refine tr_ext rfl ?_
  intro k
  by_cases t : k = G.width a
  · subst k
    exact (ite_eq_left rfl).trans l.here.symm
  exact ite_eq_right t

theorem tr_mul (l : Trace G a) (m z : Number G a) : (l.replace m).replace z = l.replace z := by
  refine tr_ext rfl ?_
  intro k
  simp only [Trace.replace]
  split <;> simp_all

end

def turn (u : Spin) (x : CutNode p) : CutNode p :=
  ⟨x.host,x.side,x.ok,x.trace.replace (spin u x.trace.num)⟩

@[simp] theorem turn_one (x : CutNode p) : turn 1 x = x := by
  simp only [turn,spin_one,tr_id]

theorem turn_mul (u v : Spin) (x : CutNode p) : turn u (turn v x) = turn (u.trans v) x := by
  change CutNode.mk _ _ _ ((x.trace.replace _).replace (spin u (spin v x.trace.num))) = _
  rw [tr_mul,spin_mul]
  rfl

@[simp] theorem undo (u : Spin) (x : CutNode p) : turn u.symm (turn u x) = x := by
  rw [turn_mul,Equiv.symm_trans_self]
  exact turn_one x

def action (p : ℕ) : Motion (Ink p) where
  active
    | root => False
    | marked _ => True
  act u
    | root => root
    | marked x => marked (turn u x)
  one := by rintro (_|x); · rfl
            exact congrArg marked (turn_one x)
  comp := by
    rintro u v (_|x)
    · rfl
    exact congrArg marked (turn_mul u v x)
  stays := by rintro _ (_|_) <;> exact Iff.rfl
  still := by
    rintro _ (_|_) e
    · rfl
    exact (e trivial).elim

theorem compat (p : ℕ) : (action p).Compatible (· ≤ ·) := by
  rintro (_|x) (_|y) e
  · exact ⟨Iff.rfl,fun _ => e⟩
  · exact (show False from e).elim
  · exact (show False from e).elim
  exact ⟨Iff.rfl,fun u => spin_fits u (show x.trace.num.Fits y.trace.num from e)⟩

#print axioms compat

end Ink

end
end SCG.GMT
