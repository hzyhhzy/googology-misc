import SCGJoinWidth
import SCGShore

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}
variable [Fintype V] {k : ℕ}

/-- A minimum cut lower bound between two nested shores. -/
def Interval (G : Graph V) (k : ℕ) (t s : Set V) :=
  ∀ v, t ⊆ v → v ⊆ s → k ≤ G.width v

theorem cross_two (j : Joined G.Adj s) (h : Joined G.Adj sᶜ)
    (a : (s ∩ t).Nonempty) (b : (s ∩ tᶜ).Nonempty)
    (c : (sᶜ ∩ t).Nonempty) (d : (sᶜ ∩ tᶜ).Nonempty) : 2 ≤ G.width t := by
  have v := width_split j a b
  have w := width_split h c d
  have z := G.uncross s t
  have y := G.uncross s tᶜ
  rw [width_compl] at w
  rw [width_compl,compl_compl] at y
  omega

theorem Interval.trans (a : G.Interval k t s) (b : G.Interval k u t)
    (cut : G.Shore t) (h : u.Nonempty) (l : sᶜ.Nonempty)
    (f : u ⊆ t) (g : t ⊆ s) : G.Interval k u s := by
  intro v m n
  by_cases p : t ⊆ v
  · exact a v p n
  by_cases q : v ⊆ t
  · exact b v m q
  have small := cut.small
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := l
  obtain ⟨z,hz,kz⟩ := Set.not_subset.mp p
  obtain ⟨w,hw,kw⟩ := Set.not_subset.mp q
  have jt := cut.back (fun d => kz ((d (f hx) hz) ▸ (m hx)))
  have two := cross_two (t := v) cut.joined jt ⟨x,f hx,m hx⟩ ⟨z,hz,kz⟩
    ⟨w,kw,hw⟩ ⟨y,fun d => hy (g d),fun d => hy (n d)⟩
  have i := b (t ∩ v) (fun _ d => ⟨f d,m d⟩) Set.inter_subset_left
  have o := a (t ∪ v) Set.subset_union_left (Set.union_subset g n)
  have z := G.submodular t v
  omega

theorem round_cut (j : Joined G.Adj s) (sm : G.width s ≤ 3)
    (a : (s ∩ t).Nonempty) (b : (s ∩ tᶜ).Nonempty) :
    G.width (s ∪ t) ≤ G.width t ∨ G.width (sᶜ ∩ t) ≤ G.width t := by
  have u := width_split j a b
  have v := G.submodular s t
  have w := G.uncross s tᶜ
  rw [compl_compl,width_compl] at w
  omega

#print axioms Interval.trans
#print axioms round_cut

end
end SCG.Graph
