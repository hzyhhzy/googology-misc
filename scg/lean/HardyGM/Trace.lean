import HardyGM.Fan
import GraphMinor.Surface.WordSpace

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Polygon
open GraphMinor GraphMinor.Surface Set Topology Metric

local notation "𝕀" => unitInterval
variable {n : ℕ} {d d' : Bool} {a b : Fin n × Bool} {u v : 𝕀}

def turn (d : Bool) (t : 𝕀) : ℝ := if d then 1-t.val/2 else t.val/2

theorem turn_mem (d : Bool) (u : 𝕀) : turn d u ∈ Icc (0:ℝ) 1 := by
  cases d <;> simp [turn] <;> constructor <;> linarith [u.2.1,u.2.2]

theorem turn_open (d : Bool) (h : u ≠ 0) : turn d u ∈ Ioo (0:ℝ) 1 := by
  have k : u.val ≠ 0 := fun l => h (Subtype.ext l)
  have p := lt_of_le_of_ne u.2.1 (Ne.symm k)
  cases d <;> simp only [turn,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> linarith [u.2.2]

theorem turn_inv {u v : 𝕀} (w : turn d u = turn d' v) :
    u = v ∧ (u ≠ 1 → d = d') := by
  have h : u.val = v.val := by
    cases d <;> cases d' <;> simp [turn] at w <;> linarith [u.2.2,v.2.2]
  refine ⟨Subtype.ext h,fun q => ?_⟩
  have r : u.val ≠ 1 := fun l => q (Subtype.ext l)
  cases d <;> cases d'
  · rfl
  · simp [turn] at w
    exact (r (by linarith)).elim
  · simp [turn] at w
    exact (r (by linarith)).elim
  rfl

theorem turn_span {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    ∃ (d : Bool) (u : 𝕀), turn d u = t := by
  rcases le_total t (1/2) with l|l
  · refine ⟨false,⟨2*t,by constructor <;> linarith [h.1]⟩,?_⟩
    simp [turn]
  refine ⟨true,⟨2*(1-t),by constructor <;> linarith [h.2]⟩,?_⟩
  simp [turn]

def walk (a : Fin n × Bool) (u : 𝕀) := per n (a.1.val + turn a.2 u)

theorem walk_norm (a : Fin n × Bool) (u : 𝕀) : ‖walk a u‖ = 1 := norm_per _ _

theorem walk_ident (h : walk a u = walk b v) (q : u ≠ 0) :
    u = v ∧ (u ≠ 1 → a = b) := by
  obtain ⟨i,l⟩ := side_unique a.1.isLt b.1.isLt (turn_open a.2 q) (turn_mem b.2 v) h
  exact ⟨(turn_inv l).1,fun j => Prod.ext (Fin.ext i) ((turn_inv l).2 j)⟩

theorem walk_faithful (h : walk a u = walk b v) : u = v := by
  by_cases q : u = 0
  · by_cases w : v = 0
    · exact q.trans w.symm
    exact (walk_ident h.symm w).1.symm
  exact (walk_ident h q).1

theorem walk_arc (a : Fin n × Bool) : IsArcMap (walk a) := by
  refine ⟨?_,fun _ _ h => walk_faithful h⟩
  unfold walk
  apply (continuous_per _).comp
  unfold turn
  split_ifs <;> fun_prop

#print axioms walk_arc

end Rates.Polygon
end
end SCG.Hardy
