import SCGCellSize

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
open Finset
variable [Fintype V] {σ : V → I} {i j : I}

namespace Cells
variable (h : G.Cells σ) [Fintype I] (l : 5 < Fintype.card I)
include h l

theorem independent_constant (r : Solid σ t) (d : ¬ContainsPair G σ t)
    (u : G.width t ≤ 3) (a : x ∈ t) (b : y ∈ t) : σ x = σ y := by
  by_contra ne
  have p : areaOf σ (σ x) ⊆ t := fun _ m => r.shift a (Eq.symm m)
  have q : areaOf σ (σ y) ⊆ t := fun _ m => r.shift b (Eq.symm m)
  have k := card_le_card (union_subset (independent_exit r d p) (independent_exit r d q))
  rw [card_union_of_disjoint (rim_sep (disjoint_area ne))] at k
  change G.width _ + G.width _ ≤ G.width _ at k
  rw [h.cubic l,h.cubic l] at k
  omega

theorem small_cut (r : Solid σ t) (u : G.width t ≤ 3) :
    (∀ x ∈ t, ∀ y ∈ t, σ x = σ y) ∨ (∀ x ∈ tᶜ, ∀ y ∈ tᶜ, σ x = σ y) := by
  by_cases p : ContainsPair G σ t
  · exact Or.inr (fun _ a _ b => h.independent_constant l r.compl
      (h.one_side p u) (by simpa) a b)
  exact Or.inl (fun _ a _ b => h.independent_constant l r p u a b)

end Cells

variable {n : ℕ} {τ : V → Fin n}

namespace Division
variable (h : G.Division s τ) (big : 4 < n)
include h big

omit h in
theorem many : 5 < Fintype.card (Option (Fin n)) := by
  simp only [Fintype.card_option,Fintype.card_fin]
  omega

theorem above : G.width s = 3 := by
  simpa only [cap_none,width_compl] using h.cells.cubic (many big) none

theorem below (i) : G.width (zoneOf s τ i) = 3 := by
  simpa only [cap_some] using h.cells.cubic (many big) (some i)

#print axioms above
#print axioms below
end Division

end
end SCG.Graph
