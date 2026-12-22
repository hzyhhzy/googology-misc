import SCGPanel
import SCGRectangle

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
inductive Run : List (Fin n) → Fin n → Fin n → Prop where
  | one (i) : Run [i] i i
  | step {l i j k} : i.val + 1 = j.val → Run l j k → Run (i::l) i k

variable {l : List (Fin n)} {i j k : Fin n}

theorem Run.exists_list (i j : Fin n) (e : i ≤ j) : ∃ l, Run l i j := by
  rcases e.eq_or_lt with rfl|k
  · exact ⟨_,.one i⟩
  let t : Fin n := ⟨i.val+1,by omega⟩
  obtain ⟨l,u⟩ := Run.exists_list t j (show i.val+1 ≤ j.val from k)
  exact ⟨_,.step (j := t) rfl u⟩
termination_by j.val - i.val
decreasing_by omega

theorem Run.bounds (h : Run l i j) : i ≤ j := by
  induction h with
  | one => exact le_rfl
  | step _ _ ih => omega

theorem Run.mem (h : Run l i j) (k : Fin n) : k ∈ l ↔ i ≤ k ∧ k ≤ j := by
  induction h with
  | one => simp; omega
  | step _ h ih =>
    have := h.bounds
    rw [List.mem_cons,ih]
    omega

theorem Run.sorted (h : Run l i j) : l.Pairwise (· < ·) := by
  induction h with
  | one => simp
  | step e h ih =>
    exact List.pairwise_cons.mpr ⟨fun k t => by have := (h.mem k).mp t; omega,ih⟩

inductive Pairs : List (Fin n) → Prop where
  | nil : Pairs []
  | add {i j : Fin n} {l} : i.val % 2 = 0 → i.val+1 = j.val → Pairs l → Pairs (i::j::l)

theorem Run.pair {l : List (Fin n)} {i j : Fin n} (h : Run l i j) (a : i.val % 2 = 0) (b : j.val % 2 = 1) : Pairs l := by
  cases h with
  | one => omega
  | step e t =>
    cases t with
    | one => exact .add a e .nil
    | step z r => exact .add a e (Run.pair r (by omega) b)
termination_by l.length

variable [Size n]

def line (n : ℕ) [Size n] : List (Fin n) :=
  (Run.exists_list (first n) (last n) (Nat.zero_le _)).choose

theorem run (n : ℕ) [Size n] : Run (line n) (first n) (last n) :=
  (Run.exists_list (first n) (last n) (Nat.zero_le _)).choose_spec

@[simp] theorem mem_line (i : Fin n) : i ∈ line n := by
  rw [(run n).mem]
  exact ⟨Nat.zero_le _,show i.val ≤ n-1 by omega⟩

theorem line_pairs (n : ℕ) [Size n] : Pairs (line n) :=
  (run n).pair rfl (by have := even n; have := low n; rw [last_val]; omega)

theorem Pairs.twin_eq (e : i.val+1 = j.val) (u : i.val%2 = 0) : twin i = j :=
  Fin.ext (by simp [twin,u,e])

#print axioms line_pairs

end Cylinder

end
end SCG.Graph
