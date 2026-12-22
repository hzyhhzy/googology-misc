import SCGSolidBond

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable {σ : V → I} {i j : I}

theorem disjoint_area (ne : i ≠ j) : Disjoint (areaOf σ i) (areaOf σ j) :=
  Set.disjoint_left.mpr fun _ a b => ne (Eq.trans (Eq.symm a) b)

variable [Fintype V]

/-- The only bonds of size at most three in the quotient are those
isolating a single cell. -/
structure Cells (G : Graph V) [Fintype V] (σ : V → I) : Prop where
  connected : Joined G.Adj Set.univ
  unit : ∀ i, Joined G.Adj (areaOf σ i) ∧ G.width (areaOf σ i) ≤ 3
  isolate : ∀ t, Solid σ t → Joined G.Adj t → Joined G.Adj tᶜ → G.width t ≤ 3 →
    ∃ i, t = areaOf σ i ∨ tᶜ = areaOf σ i

namespace Cells
variable (h : G.Cells σ)
include h

theorem index (a : areaOf σ i ⊆ areaOf σ j) : i = j := by
  obtain ⟨x,m⟩ := (h.unit i).1.some
  exact (show σ x = i from m).symm.trans (a m)

theorem corridor (i j : I) :
    G.Interval (min (G.width (areaOf σ i)) (G.width (areaOf σ j)))
      (areaOf σ i) (areaOf σ j)ᶜ := by
  intro t u v
  by_contra! w
  have c : G.width t < G.width (areaOf σ i) := lt_of_lt_of_le w (min_le_left ..)
  have d : G.width t < G.width (areaOf σ j) := lt_of_lt_of_le w (min_le_right ..)
  obtain ⟨o,a,b,k,r,x,y⟩ := solid_bond h.connected h.unit (solid_area _ _) (solid_area _ _)
    (h.unit i).1 (h.unit j).1 u (fun _ p q => v q p)
  obtain ⟨l,e|e⟩ := h.isolate o r x y (k.trans (c.le.trans (h.unit i).2))
  · rw [e] at a k
    obtain rfl := h.index a
    exact c.not_ge k
  · rw [← width_compl G o,e] at k
    rw [e] at b
    obtain rfl := h.index b
    exact d.not_ge k

omit h in
def ContainsPair (G : Graph V) (σ : V → I) (t : Set V) :=
  ∃ i j, i ≠ j ∧ areaOf σ i ⊆ t ∧ areaOf σ j ⊆ t ∧
    Touches G.Adj (areaOf σ i) (areaOf σ j)

theorem pair_whole (a : ContainsPair G σ t) :
    ∃ u, u ⊆ t ∧ Joined G.Adj u ∧ Solid σ u ∧ ∀ i, ¬u ⊆ areaOf σ i := by
  obtain ⟨i,j,ne,b,c,r⟩ := a
  exact ⟨_,Set.union_subset b c, (h.unit i).1.union (h.unit j).1 (fun _ _ => Adj.symm) r,
    (solid_area σ i).union (solid_area σ j),fun _ v =>
      ne ((h.index (Set.subset_union_left.trans v)).trans
        (h.index (Set.subset_union_right.trans v)).symm)⟩

theorem one_side (a : ContainsPair G σ t) (k : G.width t ≤ 3) :
    ¬ ContainsPair G σ tᶜ := by
  intro b
  obtain ⟨u,d,f,r,p⟩ := h.pair_whole a
  obtain ⟨v,e,g,l,q⟩ := h.pair_whole b
  obtain ⟨o,m,n,z,w,x,y⟩ := solid_bond h.connected h.unit r l f g d e
  obtain ⟨i,u|u⟩ := h.isolate o w x y (z.trans k)
  · exact p i (u ▸ m)
  exact q i (u ▸ n)

#print axioms corridor
#print axioms one_side
end Cells

end
end SCG.Graph
