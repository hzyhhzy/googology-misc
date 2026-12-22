import GM.RootCut

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
theorem Sound.all (_g : Sound G) (u : G.Adj v x) (l : G.Adj v y) (a : G.Adj v z)
    (p : x ≠ y) (q : x ≠ z) (t : y ≠ z) (h : G.Adj v w) : w = x ∨ w = y ∨ w = z := by
  have f : ∀ i, G.Adj v (tri x y z i) := by
    intro i
    rcases slot_cases i with rfl|rfl|rfl
    · exact u
    · exact l
    exact a
  obtain ⟨b,c⟩ := number f (tri_inj p q t)
  obtain ⟨j,d⟩ := h
  have e : w = tri x y z (b.symm j) := d.symm.trans
    ((congrArg (N G v) (b.apply_symm_apply j).symm).trans (c _))
  rcases slot_cases (b.symm j) with k|k|k <;> rw [k] at e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  exact Or.inr (Or.inr e)

theorem Sound.eq_dart (g : Sound G) {d e : Dart V} (a : d.1 = e.1)
    (b : (G.mate d).1 = (G.mate e).1) : d = e := by
  rcases d with ⟨x,i⟩
  rcases e with ⟨y,j⟩
  obtain rfl : x = y := a
  exact Prod.ext rfl (g.inj x b)

theorem other (i : Slot) : ∃ j k : Slot, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  revert i
  decide

namespace Sides

omit [Fintype V] in
theorem swap (s : Sides G r A B) : Sides G r B A :=
  ⟨s.right,s.left,s.diff.symm,s.high,s.low,s.hitB,s.hitA⟩

theorem tip (s : Sides G r A B) (g : Sound G) (i : Slot) (d : G.Adj (N G r i) x) :
    x = r ∨ x ∈ A ∨ x ∈ B := by
  obtain ⟨a,m,h⟩ := s.hitA i
  obtain ⟨b,n,k⟩ := s.hitB i
  have l : a ≠ b := fun e => disjoint_left.mp s.diff m (e.symm ▸ n)
  rcases g.all (adj _ _ _).symm h k (s.low m).1.symm (s.high n).1.symm l d with k|rfl|rfl
  · exact Or.inl k
  · exact Or.inr (Or.inl m)
  exact Or.inr (Or.inr n)

theorem unique (s : Sides G r A B) (g : Sound G) (u : a ∈ A) (l : b ∈ A)
    (h : G.Adj (N G r i) a) (k : G.Adj (N G r i) b) : a = b := by
  obtain ⟨c,n,t⟩ := s.hitB i
  have q : a ≠ c := fun e => disjoint_left.mp s.diff u (e.symm ▸ n)
  rcases g.all (adj _ _ _).symm h t (s.low u).1.symm (s.high n).1.symm q k with e|e|e
  · exact ((s.low l).1 e).elim
  · exact e.symm
  exact (disjoint_left.mp s.diff l (e.symm ▸ n)).elim

theorem first (s : Sides G r A B) (g : Sound G) (i : Slot) : both G (N G r i) r := by
  obtain ⟨j,k,l,t,q⟩ := other i
  have e := (g.inj r).ne l
  have f := (g.inj r).ne t
  exact swing g (adj _ _ _).symm (adj G r i) (adj G r j) (adj G r k)
    (A := ∅) ⟨notMem_empty _,notMem_empty _,Or.inl ⟨rfl,rfl,rfl⟩⟩ s.low s.high
    s.left s.right (disjoint_empty _).symm (disjoint_empty _).symm s.diff
    e.symm f.symm (notMem_empty _) (notMem_empty _) (far s.low (adj _ _ _))
    (far s.high (adj _ _ _)) (s.hitA i) (s.hitB i) (s.hitA j) (s.hitA k) (s.hitB j)
    (s.hitB k) e f ((g.inj r).ne q)

#print axioms first
end Sides

end Cubic

end
end SCG.GMT
