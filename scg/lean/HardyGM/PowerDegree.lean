import HardyGM.State

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Rates
namespace Estimate

/-- A polynomial upper estimate. The coefficient is independent of the input. -/
def Degree (r : ℕ) (f : ℕ → ℕ) := ∃ c : ℕ, ∀ n, f n ≤ c*(n+1)^r
namespace Degree
variable {r s : ℕ} {f g : ℕ → ℕ}

theorem const (r c : ℕ) : Degree r (fun _ => c) :=
  ⟨c,fun _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))⟩

theorem var (r : ℕ) (l : 0 < r) : Degree r (fun n => n) :=
  ⟨1,fun _ => (Nat.le_succ _).trans ((Nat.le_pow l).trans_eq (one_mul _).symm)⟩

theorem add (a : Degree r f) (b : Degree r g) : Degree r (fun n => f n+g n) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  refine ⟨i+j,fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (u n) (v n)

theorem mul (a : Degree r f) (b : Degree s g) : Degree (r+s) (fun n => f n*g n) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  refine ⟨i*j,fun n => ?_⟩
  rw [Nat.pow_add,Nat.mul_mul_mul_comm i j]
  exact Nat.mul_le_mul (u n) (v n)

theorem left (c : ℕ) (a : Degree r f) : Degree r (fun n => c*f n) := by
  simpa only [zero_add] using (const 0 c).mul a

theorem right (a : Degree r f) (c : ℕ) : Degree r (fun n => f n*c) :=
  a.mul (const 0 c)

theorem elem (a : Degree r f) : Elementary f := by
  obtain ⟨i,u⟩ := a
  exact ((Elementary.const i).mul
    ((Elementary.var.add (Elementary.const 1)).pow (Elementary.const r))).of_le u

theorem comp (a : Degree r f) (b : Degree 1 g) : Degree r (fun n => f (g n)) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b.add (const _ 1)
  refine ⟨i*j^r,fun n => ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact (u _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((v n).trans_eq (by rw [pow_one])) _))

end Degree

theorem line_degree : Degree 2 Graph.lineLimit := by
  rw [show Graph.lineLimit = _ from funext line_limit_eq]
  have t := (Degree.var 1 (by decide)).add (Degree.const 1 3)
  exact ((Degree.const 2 17).add ((t.add (Degree.const 1 2)).mul t)).right 2

#print axioms Degree.comp
#print axioms line_degree

end Estimate
end
end SCG.Hardy
