import HardyTame
import HardyComparison
import SCGExcludeLine

namespace SCG.Hardy
open scoped Classical
noncomputable section


variable {f g : ℕ → ℕ} {F : ℕ → ℕ → ℕ}

theorem line_limit_eq (p : ℕ) :
    Graph.lineLimit p = (17 + (p+3+2)*(p+3))*2 := by
  change Fintype.card (Fin (Graph.testPalette p).n × Bool) = _
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  rfl

theorem line_poly : Poly Graph.lineLimit := by
  rw [show Graph.lineLimit = _ from funext line_limit_eq]
  have e := Poly.var.add (Poly.const 3)
  exact ((Poly.const 17).add ((e.add (Poly.const 2)).mul e)).mul (Poly.const 2)

theorem range_witness (r : ℕ) (h : ℕ → ℕ) :
    ∃ i ≤ r, (Finset.range r).sup h ≤ h i := by
  cases r with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ r =>
    obtain ⟨i,t,w⟩ := Finset.exists_mem_eq_sup (Finset.range (r+1))
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩ h
    exact ⟨i,(Finset.mem_range.mp t).le,w.le⟩

namespace Elementary

theorem max (a : Elementary f) (b : Elementary g) :
    Elementary (fun n => Max.max (f n) (g n)) :=
  (a.add b).of_le (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem sub (a : Elementary f) (g : ℕ → ℕ) : Elementary (fun n => f n - g n) :=
  a.of_le (fun _ => Nat.sub_le ..)

theorem div (a : Elementary f) (g : ℕ → ℕ) : Elementary (fun n => f n / g n) :=
  a.of_le (fun _ => Nat.div_le_self ..)

theorem mod (a : Elementary f) (g : ℕ → ℕ) : Elementary (fun n => f n % g n) :=
  a.of_le (fun _ => Nat.mod_le ..)

theorem sup (a : Elementary f)
    (b : ∀ g, Elementary g → Elementary (fun n => F n (g n))) :
    Elementary (fun n => (Finset.range (f n)).sup (F n)) := by
  choose i p q using fun n => range_witness (f n) (F n)
  exact (b i (a.of_le p)).of_le q

end Elementary

namespace Tame

theorem sub (a : Tame f) (g : ℕ → ℕ) : Tame (fun n => f n - g n) :=
  a.of_le (fun _ => Nat.sub_le ..)

theorem div (a : Tame f) (g : ℕ → ℕ) : Tame (fun n => f n / g n) :=
  a.of_le (fun _ => Nat.div_le_self ..)

theorem mod (a : Tame f) (g : ℕ → ℕ) : Tame (fun n => f n % g n) :=
  a.of_le (fun _ => Nat.mod_le ..)

theorem min (a : Tame f) (g : ℕ → ℕ) : Tame (fun n => Min.min (f n) (g n)) :=
  a.of_le (fun _ => min_le_left ..)

theorem sup (a : Tame f)
    (b : ∀ g, Tame g → Tame (fun n => F n (g n))) :
    Tame (fun n => (Finset.range (f n)).sup (F n)) := by
  choose i p q using fun n => range_witness (f n) (F n)
  exact (b i (a.of_le p)).of_le q

end Tame

#print axioms line_poly
#print axioms Elementary.sup
#print axioms Tame.sup

end
end SCG.Hardy
