import GM.OrbitEnlarge
import GM.OrbitRoot
import GM.Decompose

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper
namespace Grove
variable {I : Type} {ι : I → Type} {r j k : ℕ}
  {T : ∀ i, RootedTree (ι i)} {rank : ∀ i, ι i → ℕ}
open GraphMinor.GM18
variable {α β Ω : Type} [Preorder Ω] {P : Frame j}
  {D : Family P I} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β}
variable {b0 : Charge}
namespace Orbit
variable {A : Motion Ω}

theorem at_root (c : A.Compatible (· ≤ ·)) (h : ∀ i, IsRootedDecomposition (H i) (T i) (τ i)) {i m}
    (a : A.sim (piece H T τ) ⟨i,(T i).root⟩ ⟨m,(T m).root⟩) : A.sim H i m := by
  change A.flex ((H i).restrict (GM04.cross (τ i) ((T i).subtreeAt (T i).root) _))
    ((H m).restrict (GM04.cross (τ m) ((T m).subtreeAt (T m).root) _)) at a
  rw [cross_subtreeAt_root, cross_subtreeAt_root, (h i).isTreeDecomposition.cross_verts_eq,
    (h m).isTreeDecomposition.cross_verts_eq] at a
  exact Motion.trans c (Motion.trans c (A.of_sim (simulated_of_agrees
    (Patchwork.agrees_restrict_self (H i)).symm)) a)
    (A.of_sim (simulated_of_agrees (Patchwork.agrees_restrict_self (H m))))

theorem treeBound (c : A.Compatible (· ≤ ·)) (v0 : Visible b0 P) (h : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
    (bd : ∀ i, ∀ u ∈ (T i).edges, (τ i u).roots.length ≤ k)
    (loc : (strata T τ).LocalCost b0 (nodeFamily D ι) (A.sim (piece H T τ)) (k+2)) :
    Paid b0 D (A.sim H) := by
  have b : ∀ i, ∀ u ∈ (T i).edges, order T τ i u ≤ k := by
    intro i u e
    rw [order,(h i).isTreeDecomposition.edgeOrder_eq_length_roots e]
    exact bd i u e
  have l : Linked T (order T τ) (A.sim (piece H T τ)) :=
    fun i v h₁ u h₂ a e g => A.of_sim (Grove.linked h i v h₁ u h₂ a e g)
  have a := Grove.fixed (R := A.sim (piece H T τ)) v0 (fun x y => Motion.trans c x y) l b loc
  exact a.rename (f := fun i : I => (⟨i,(T i).root⟩ : Sigma ι))
    (fun _ _ d => d) (fun _ _ _ _ _ e => at_root c h e)

variable [Infinite β] [∀ i, Fintype (ι i)] {C : Family P (PartialPatchwork Ω α β)}
  {Y : Family P Ω} {S : ∀ i, SimpleGraph (ι i)} {σ : ∀ i, ι i → Hypergraph α β}

/-- The quantitative analogue of the rooted step of GM XVIII (6.6).
The choice of a state may depend on the object. -/
theorem rootedBound (pres : ∀ i, ∃ s, D.on s i) (a : Paid b0 Y (· ≤ ·))
    (u : ∀ s i, D.on s i → uses Y s (H i)) (c : A.Price b0 C) (ac : A.Compatible (· ≤ ·))
    (wΩ : WellQuasiOrderedLE Ω) (wC : WellBehaved (support C))
    (bound : ∀ s X, (allRoots C).on s X → X.G.roots.length ≤ k)
    (root : ∀ i, IsRootless (H i))
    (proper : ∀ i, IsProper (H i).G.toHypergraph (S i) (σ i))
    (pieces : ∀ s i, D.on s i → ∀ v X,
      IsPiece (toPartialPatchwork (H i)) (S i) (σ i) v X → C.on s X)
    (allT : ∀ i, (T i).verts = Finset.univ)
    (eqS : ∀ i, arborescenceUnderlying (T i) = S i)
    (dec : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
    (eqσ : ∀ i v, (τ i v).toHypergraph = σ i v) :
    Paid b0 D (A.sim H) := by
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
  apply treeBound ac a.vis dec bd
  intro r _ _ l _ Q f U W L w _ d _ children _
  have base : A.Price b0 ((allRoots C).pull f) := Motion.Price.pull (Motion.Price.allRoots c) f
  have tips : A.Price b0 (congruent (totals W (piece H T τ))) :=
    Motion.Price.congruent (Motion.Price.totals w)
  have wt : WellBehaved (support (congruent (totals W (piece H T τ)))) := by
    have v := all_nodes wΩ wC root proper
      (fun i p X e => ⟨_,pieces _ i (pres i).choose_spec p X e⟩) allT eqS dec eqσ bd
    apply (wellBehaved_equivClosure
      (wb_of_nodes wΩ (Set.partiallyWellOrderedOn_univ_iff.mpr v))).mono
    rintro X ⟨s,U,⟨x,_,rfl⟩,e⟩
    exact ⟨_,⟨_,⟨x,Set.mem_univ _,rfl⟩,rfl⟩,e⟩
  refine Motion.Price.total (base.enlarge tips wt) ac (a.pull f) wΩ ?_ ?_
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
    (u : ∀ s i, D.on s i → uses Y s (H i)) (c : A.Price b0 C) (ac : A.Compatible (· ≤ ·))
    (wΩ : WellQuasiOrderedLE Ω) (wC : WellBehaved (support C))
    (bound : ∀ s X, (allRoots C).on s X → X.G.roots.length ≤ k)
    (root : ∀ i, IsRootless (H i)) (rob : ∀ i, (H i).IsRobust)
    (td : ∀ i, GM10.IsTreeDecomposition (H i).G.toHypergraph (S i) (σ i))
    (rot : ∀ i, GM18.IsRotund (H i).G.toHypergraph (S i) (σ i))
    (proper : ∀ i, IsProper (H i).G.toHypergraph (S i) (σ i))
    (pieces : ∀ s i, D.on s i → ∀ v X,
      IsPiece (toPartialPatchwork (H i)) (S i) (σ i) v X → C.on s X) :
    Paid b0 D (A.sim H) := by
  choose T τ v e d g using fun i => orient (root i) (rob i) (td i) (rot i)
  exact rootedBound pres a u c ac wΩ wC bound root proper pieces v e d g

#print axioms rotundBound
end Orbit

end Grove

end
end SCG.GMT
