import SCGFoldedColumn

namespace SCG.Graph.Cylinder
noncomputable section
open Finset
open scoped Classical
variable {s : ℕ}
namespace Scale
def m (s : ℕ) := 3*s+6
def grid (s : ℕ) := m s * m s
def cap (s : ℕ) := 3 * grid s
def extra (s : ℕ) := grid s + 6
def zones (s : ℕ) := extra s + cap s
def defects (s : ℕ) := allowance s + cap s + extra s
def stride (s : ℕ) := 2 * (2 * defects s + 1)
def span (s : ℕ) := stride s * m s
def size (s : ℕ) := 2 * (stride s * (zones s + 1))

theorem m_big (s : ℕ) : 3*s + 5 < m s := by unfold m; omega
theorem m_pos (s : ℕ) : 0 < m s := by unfold m; omega
theorem large (s : ℕ) : s < m s := by unfold m; omega
theorem grid_large (s : ℕ) : s < grid s :=
  (large s).trans_le (Nat.le_mul_of_pos_left _ (m_pos s))

theorem enough (s : ℕ) : s < defects s := by
  have := grid_large s
  unfold defects extra
  omega

theorem cost_lt (s : ℕ) : allowance s < defects s := by unfold defects extra; omega
theorem stride_large (s : ℕ) : 4 * defects s < stride s := by unfold stride; omega
theorem stride_pos (s : ℕ) : 2 ≤ stride s := by unfold stride; omega
theorem even_stride (s : ℕ) : stride s % 2 = 0 := by unfold stride; omega

theorem span_big (s : ℕ) : allowance s < span s := by
  have h := stride_large s
  have z := cost_lt s
  exact (show allowance s < stride s by omega).trans_le
    (Nat.le_mul_of_pos_right _ (m_pos s))

theorem half (s : ℕ) : stride s ≤ stride s * (zones s+1) :=
  Nat.le_mul_of_pos_right _ (by omega)

instance instSize (s : ℕ) : Size (size s) where
  low := by have := half s; have := stride_pos s; unfold size; omega
  even := by unfold size; omega

theorem defects_lt (s : ℕ) : defects s < size s := by
  have := half s
  have := stride_large s
  unfold size
  omega

theorem cut_lt (s : ℕ) : s < size s := (enough s).trans (defects_lt _)

theorem bands (s : ℕ) : Bands (size s) (m s) (span s) := by
  refine ⟨Nat.zero_lt_of_lt (span_big s),?_⟩
  have h : grid s ≤ zones s + 1 := by unfold zones extra; omega
  have z := Nat.mul_le_mul_left (stride s) h
  unfold span size
  rw [Nat.mul_assoc]
  exact z.trans (by omega)

def column {s : ℕ} (i : Fin (zones s)) : Fin (size s) :=
  ⟨stride s * i.val,by
    have v := Nat.mul_le_mul_left (stride s) (i.isLt.le)
    rw [size,Nat.mul_succ]
    have := stride_pos s
    omega⟩

theorem column_even (i : Fin (zones s)) : (column i).val % 2 = 0 := by
  change (stride s * i.val) % 2 = 0
  rw [Nat.mul_mod,even_stride,zero_mul,Nat.zero_mod]

theorem project_column (i : Fin (zones s)) :
    Panel.project (column i) = stride s * i.val := by
  apply Panel.project_left
  change 2 * (stride s * i.val) < 2 * (stride s * (zones s+1))
  have u := Nat.mul_le_mul_left (stride s) i.isLt.le
  rw [Nat.mul_succ]
  have := stride_pos s
  omega

theorem spaced {i j : Fin (zones s)}
    (u : Panel.gap (Panel.project (column i)) (Panel.project (column j)) ≤ 4 * defects s) :
    i = j := by
  rw [project_column,project_column] at u
  have h := stride_large s
  unfold Panel.gap at u
  have v {a b : ℕ} (t : a < b) : stride s * a + stride s ≤ stride s * b := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left (stride s) t
  rcases lt_trichotomy i.val j.val with k|k|k
  · have := v k; omega
  · exact Fin.ext k
  have := v k; omega

theorem column_inj : Function.Injective (column (s := s)) := by
  intro i j e
  exact spaced (by rw [e,Panel.gap_self]; omega)

#print axioms spaced
end Scale

end
end SCG.Graph.Cylinder
