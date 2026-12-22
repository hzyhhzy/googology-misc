import SCGSpacing

namespace SCG.Graph.Cylinder
noncomputable section
open Finset
open scoped Classical
variable {s : ℕ}
abbrev Cord (m : ℕ) := Fin m × Fin m × Bool
abbrev Stamp (s : ℕ) := (Fin (s+1) × Bool) × (Fin s → Fin (s+1))

open Scale

namespace Stamp
variable {S : Stamp s}
abbrev rank (S : Stamp s) := S.1.1
abbrev special (S : Stamp s) := S.1.2
def chords (S : Stamp s) := if S.special then m s else 0
abbrev width (S : Stamp s) (x : Fin s) := (S.2 x).val
abbrev Outer (S : Stamp s) := Σ x : Fin s, Fin (S.width x)
abbrev Ends (S : Stamp s) := Cord S.chords ⊕ S.Outer
abbrev Space (S : Stamp s) := Site (size s) ⊕ S.Ends

theorem chords_le (S : Stamp s) : S.chords ≤ m s := by unfold chords; split <;> omega
theorem width_le (S : Stamp s) (i : Fin s) : S.width i ≤ s := Nat.le_of_lt_succ (S.2 i).isLt

def strand (x : Cord S.chords) : ℕ :=
  2 * (m s * x.1.val + x.2.1.val) + x.2.2.toNat

def lineNo (x : S.Outer) : ℕ := m s * x.1.val + x.2.val

theorem strand_lt (x : Cord S.chords) : strand (S := S) x < 2*grid s := by
  have h := Drum.Layout.block_lt (x.1.isLt.trans_le S.chords_le)
    (x.2.1.isLt.trans_le S.chords_le)
  have b : x.2.2.toNat ≤ 1 := by cases x.2.2 <;> decide
  unfold strand grid
  omega

theorem line_lt (x : S.Outer) : lineNo x < grid s :=
  Drum.Layout.block_lt (x.1.isLt.trans (large s)) (x.2.isLt.trans (lt_of_le_of_lt (S.width_le _) (large _)))

theorem strand_inj : Function.Injective (strand (S := S)) := by
  rintro ⟨i,j,b⟩ ⟨x,y,c⟩ e
  have v : m s*i.val + j.val = m s*x.val+y.val ∧ b = c := by
    cases b <;> cases c <;> simp [strand] at * <;> omega
  obtain ⟨a,h⟩ := Drum.Layout.block_inj (j.isLt.trans_le S.chords_le)
    (y.isLt.trans_le S.chords_le) v.1
  exact Prod.ext (Fin.ext a) (Prod.ext (Fin.ext h) v.2)

theorem line_inj : Function.Injective (lineNo (S := S)) := by
  rintro ⟨i,j⟩ ⟨x,y⟩ e
  have w (i : Fin s) (j : Fin (S.width i)) : j.val < m s :=
    j.isLt.trans (lt_of_le_of_lt (S.width_le _) (large _))
  have t : m s * i.val + j.val = m s * x.val + y.val := e
  obtain ⟨a,h⟩ := Drum.Layout.block_inj (w i j) (w x y) t
  obtain rfl := Fin.ext a
  exact congrArg (Sigma.mk i) (Fin.ext h)

def index (S : Stamp s) : S.Ends → Fin (Scale.cap s)
  | .inl x => ⟨strand (S := S) x,by have := strand_lt (S := S) x; unfold Scale.cap; omega⟩
  | .inr x => ⟨2*grid s + lineNo x,by have := line_lt x; unfold Scale.cap; omega⟩

theorem injective (S : Stamp s) : Function.Injective S.index := by
  rintro (x|x) (y|y) e
  all_goals have u := congrArg Fin.val e; simp only [index] at u
  · exact congrArg Sum.inl (strand_inj (S := S) u)
  · have := strand_lt (S := S) x; omega
  · have := strand_lt (S := S) y; omega
  exact congrArg Sum.inr (line_inj (Nat.add_left_cancel u))

theorem count (S : Stamp s) : Fintype.card S.Ends ≤ Scale.cap s :=
  (Fintype.card_le_of_injective _ S.injective).trans_eq (Fintype.card_fin _)

def zone (S : Stamp s) (x : S.Ends) : Fin (zones s) :=
  ⟨extra s + (S.index x).val,by unfold zones; have := (S.index x).isLt; omega⟩

theorem zone_inj (S : Stamp s) : Function.Injective S.zone := by
  intro x y e
  have h : extra s + (S.index x).val = extra s + (S.index y).val := congrArg Fin.val e
  exact S.injective (Fin.ext (Nat.add_left_cancel h))

def panel (S : Stamp s) : Panel (size s) S.Ends where
  pos x := column (S.zone x)
  even _ := column_even _
  inj := column_inj.comp S.zone_inj

theorem shells (S : Stamp s) : S.panel.graph.Shells (defects s) S.panel.dist :=
  S.panel.shells fun _ _ h => S.zone_inj (spaced h)

#print axioms shells
#print axioms count

end Stamp

end
end SCG.Graph.Cylinder
