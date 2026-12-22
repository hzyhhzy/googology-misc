import GM.Rooting
import GM.NodeGlobal
import GM.Enlargement
import GM.Orient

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
variable {q : Prop}
variable [Infinite β] [∀ i, Fintype (ι i)] {C : Family P (PartialPatchwork Ω α β)}
  {Y : Family P Ω} {S : ∀ i, SimpleGraph (ι i)} {σ : ∀ i, ι i → Hypergraph α β}

/-- The quantitative analogue of the rooted step of GM XVIII (6.6).
The choice of a state may depend on the object. -/
theorem rootedBound (pres : ∀ i, ∃ s, D.on s i) (a : Paid b0 Y (· ≤ ·))
    (u : ∀ s i, D.on s i → uses Y s (H i)) (c : Guarded q b0 C)
    (wΩ : q → WellQuasiOrderedLE Ω) (wC : q → WellBehaved (support C))
    (bound : ∀ s X, (allRoots C).on s X → X.G.roots.length ≤ k)
    (root : ∀ i, IsRootless (H i))
    (proper : ∀ i, IsProper (H i).G.toHypergraph (S i) (σ i))
    (pieces : ∀ s i, D.on s i → ∀ v X,
      IsPiece (toPartialPatchwork (H i)) (S i) (σ i) v X → C.on s X)
    (allT : ∀ i, (T i).verts = Finset.univ)
    (eqS : ∀ i, arborescenceUnderlying (T i) = S i)
    (dec : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
    (eqσ : ∀ i v, (τ i v).toHypergraph = σ i v) :
    Paid b0 D (sim H) := by
  have claim := fun s i (d : D.on s i) =>
    lemma_6_6_claim_1 (𝒞 := {X | C.on s X}) (root i) (proper i) (allT i)
      (eqS i) (dec i) (eqσ i) (pieces s i d)
  have bd : ∀ i, ∀ v ∈ (T i).edges, (τ i v).roots.length ≤ k := by
    intro i v _
    obtain ⟨s,d⟩ := pres i
    obtain ⟨X,g,_,_,⟨_,h⟩,_⟩ := claim s i d v
    have e : X.G.roots = (τ i v).roots := h.roots_eq
    rw [← e]
    exact bound s X g
  apply treeBound a.vis dec bd
  intro r _ _ l _ Q f U W L w _ d _ children _
  have base : Guarded q b0 ((allRoots C).pull f) := Guarded.pull (Guarded.allRoots c) f
  have tips : Controlled b0 (congruent (totals W (piece H T τ))) :=
    Controlled.congruent (controlled_totals w)
  have wt : q → WellBehaved (support (congruent (totals W (piece H T τ)))) := by
    intro m
    have v := all_nodes (wΩ m) (wC m) root proper
      (fun i p X e => ⟨_,pieces _ i (pres i).choose_spec p X e⟩) allT eqS dec eqσ bd
    apply (wellBehaved_equivClosure
      (wb_of_nodes (wΩ m) (Set.partiallyWellOrderedOn_univ_iff.mpr v))).mono
    rintro X ⟨s,U,⟨x,_,rfl⟩,e⟩
    exact ⟨_,⟨_,⟨x,Set.mem_univ _,rfl⟩,rfl⟩,e⟩
  refine Guarded.total (Guarded.enlarge base tips wt) (a.pull f) wΩ ?_ ?_
  · rintro s ⟨i,v⟩ b
    have all : v ∈ (T i).verts := allT i ▸ Finset.mem_univ _
    have g := (dec i).isTreeDecomposition.cross_le ((T i).subtreeAt_subset_verts v)
      ((T i).self_mem_subtreeAt all)
    exact (u _ i (d _ _ b)).restrict g
  rintro s ⟨i,v⟩ b
  obtain ⟨X,g,M,e,h,t⟩ := claim _ i (d _ _ b) v
  refine ⟨X,g,M,e,h,?_⟩
  intro A m
  obtain ⟨y,k,p⟩ := t A m
  exact ⟨_,⟨⟨i,y⟩,children _ _ b _ (Child.atTree k),rfl⟩,p⟩

/-- Rank transfer from a class of pieces, with arbitrary linked rotund
decompositions and a uniform bound on the arity of the rootings. -/
theorem rotundBound (pres : ∀ i, ∃ s, D.on s i) (a : Paid b0 Y (· ≤ ·))
    (u : ∀ s i, D.on s i → uses Y s (H i)) (c : Guarded q b0 C)
    (wΩ : q → WellQuasiOrderedLE Ω) (wC : q → WellBehaved (support C))
    (bound : ∀ s X, (allRoots C).on s X → X.G.roots.length ≤ k)
    (root : ∀ i, IsRootless (H i)) (rob : ∀ i, (H i).IsRobust)
    (td : ∀ i, GM10.IsTreeDecomposition (H i).G.toHypergraph (S i) (σ i))
    (rot : ∀ i, GM18.IsRotund (H i).G.toHypergraph (S i) (σ i))
    (proper : ∀ i, IsProper (H i).G.toHypergraph (S i) (σ i))
    (pieces : ∀ s i, D.on s i → ∀ v X,
      IsPiece (toPartialPatchwork (H i)) (S i) (σ i) v X → C.on s X) :
    Paid b0 D (sim H) := by
  choose T τ v e d g using fun i => orient (root i) (rob i) (td i) (rot i)
  exact rootedBound pres a u c wΩ wC bound root proper pieces v e d g

#print axioms rootedBound
#print axioms rotundBound

end Grove

end
end SCG.GMT
