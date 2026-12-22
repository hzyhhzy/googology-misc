import GM.EmptyGrouping
import GM.Total

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper
variable {b0 : Charge}
namespace Grove
variable {I : Type} {ι : I → Type} {r j k : ℕ}
  {T : ∀ i, RootedTree (ι i)} {rank : ∀ i, ι i → ℕ}
open GraphMinor.GM18
variable {α β Ω : Type} [Preorder Ω] {P : Frame j}
  {D : Family P I} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β}
theorem link_width (G : Patchwork Ω α β) (b : G.IsRobust) (w : TreeWidthLE G.G k) :
    ∃ (T : RootedTree ℕ) (τ : ℕ → RootedHypergraph α β),
      IsRootedDecomposition G T τ ∧ WidthLE T τ k := by
  obtain ⟨T,σ,d,h,r⟩ := theorem_5_2_proved G.G k w
  let R : Set (RootedHypergraph α β) := {X | X.toHypergraph ≤ G.G.toHypergraph}
  let rel (X Y : RootedHypergraph α β) := Simulated (G.restrict X) (G.restrict Y)
  have a₁ : Axiom1 R := fun _ a _ g => g.trans a
  have a₂ : Axiom2 R rel :=
    ⟨fun _ _ => Simulated.refl _,fun _ _ _ _ _ _ u v => Simulated.trans u v⟩
  have a₃ : Axiom3 R rel := axiom3_of_isRobust b
  have e := d.cross_verts_eq
  have dc : IsTreeDecomposition (GM04.cross σ T.verts T.root) T σ := e.symm ▸ d
  have m : GM04.cross σ T.verts T.root ∈ R := by rw [e]; exact le_refl G.G.toHypergraph
  obtain ⟨τ,v,t,l⟩ := theorem_4_1_proof a₁ a₂ a₃ T σ dc m (T.edges : Set ℕ) Set.Subset.rfl r
  rw [e] at v
  refine ⟨T,τ,⟨v,l⟩,?_⟩
  intro x g
  change (τ x).toHypergraph.vertexSet.ncard ≤ _
  rw [t x g]
  exact h x g

/-- Ignore unused indices outside the finite arborescence. -/
def active (D : Family P I) (T : ∀ i, RootedTree (ι i)) : Family P (Sigma ι) :=
  (nodeFamily D ι).subset (fun x => x.2 ∈ (T x.1).verts)

theorem active_closed : (strata T τ).Closed (active D T) := by
  rintro s x y a ⟨e⟩
  exact ⟨a.1,(T _).children_subset_verts _ e⟩

variable [Infinite β] {Y : Family P Ω}
theorem bounded_width (a : Paid b0 Y (· ≤ ·))
    (u : ∀ s i, D.on s i → uses Y s (H i))
    (b : ∀ i, (H i).IsRemovable)
    (d : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
    (w : ∀ i, WidthLE (T i) (τ i) k) :
    Paid b0 D (sim H) := by
  let R := sim (piece H T τ)
  have bd : ∀ i, ∀ v ∈ (T i).edges, order T τ i v ≤ k+1 := by
    intro i v e
    rw [order,(d i).isTreeDecomposition.edgeOrder_eq_length_roots e,
      ← RootedHypergraph.ncard_rootSet]
    exact (Set.ncard_le_ncard (s := (τ i v).rootSet) (fun _ h => (τ i v).roots_subset _ h) (τ i v).vertexSet_finite).trans
      (w i v ((T i).edges_subset_verts e))
  have loc : (strata T τ).LocalCost b0 (active D T) R (k+1+2) := by
    intro r _ _ l _ Q f U W L z _ m _ children _
    have base : Controlled b0 (SmallBag.small (Ω := Ω) (α := α) (β := β) Q (k+1)) :=
      SmallBag.controlled _ _
    have tips : Controlled b0 (congruent (totals W (piece H T τ))) :=
      Controlled.congruent (controlled_totals z)
    refine Controlled.total (H := piece H T τ) (Controlled.enlarge base tips) (a.pull f) ?_ ?_
    · rintro s ⟨i,v⟩ g
      obtain ⟨x,v'⟩ := m _ _ g
      exact (u _ i x).restrict ((d i).isTreeDecomposition.cross_le
        ((T i).subtreeAt_subset_verts v) ((T i).self_mem_subtreeAt v'))
    rintro s ⟨i,v⟩ g
    have v' : v ∈ (T i).verts := (m _ _ g).2
    refine SmallBag.node (d i).isTreeDecomposition (b i) v' (w i v v') ?_
    intro y e
    exact ⟨⟨i,y⟩,children _ _ g _ (Child.atTree e),rfl⟩
  have g : (strata T τ).gap R := gap (R := R) (fun x y => Simulated.trans x y) (linked d)
  have a' := Layers.charged (R := R) a.vis g active_closed loc
    (fun x => height_le bd x.1 x.2) (fun _ => height_pos _ _)
  exact a'.rename (f := fun i : I => (⟨i,(T i).root⟩ : Sigma ι))
    (fun _ i v => ⟨v,(T i).root_mem⟩) (fun _ _ _ _ _ e => at_root d e)

#print axioms link_width
#print axioms bounded_width

end Grove

end
end SCG.GMT
