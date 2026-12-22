import GM.Grove
import GraphMinor.GM18.Section6Stars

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
def order (T : ∀ i, RootedTree (ι i)) (τ : ∀ i, ι i → RootedHypergraph α β) :=
  fun i => edgeOrder (T i) (τ i)

def piece (H : I → Patchwork Ω α β) (T : ∀ i, RootedTree (ι i))
    (τ : ∀ i, ι i → RootedHypergraph α β) (x : Sigma ι) : Patchwork Ω α β :=
  (H x.1).restrict (GM04.cross (τ x.1) ((T x.1).subtreeAt x.2) x.2)

def sim (H : I → Patchwork Ω α β) (a b : I) : Prop := GM04.Simulated (H a) (H b)

theorem linked (h : ∀ i, IsRootedDecomposition (H i) (T i) (τ i)) :
    Linked T (order T τ) (sim (piece H T τ)) := by
  intro i v hv u hu r e g
  refine (h i).isLinked v hv u hu r e ?_
  rintro w ⟨⟨a,b⟩,d⟩
  exact g w d a b

theorem at_root (h : ∀ i, IsRootedDecomposition (H i) (T i) (τ i)) {i m}
    (a : sim (piece H T τ) ⟨i,(T i).root⟩ ⟨m,(T m).root⟩) : sim H i m := by
  change GM04.Simulated ((H i).restrict (GM04.cross (τ i) ((T i).subtreeAt (T i).root) _))
    ((H m).restrict (GM04.cross (τ m) ((T m).subtreeAt (T m).root) _)) at a
  rw [cross_subtreeAt_root, cross_subtreeAt_root, (h i).isTreeDecomposition.cross_verts_eq,
    (h m).isTreeDecomposition.cross_verts_eq] at a
  exact ((simulated_of_agrees (Patchwork.agrees_restrict_self (H i)).symm).trans a).trans
    (simulated_of_agrees (Patchwork.agrees_restrict_self (H m)))

abbrev strata (T : ∀ i, RootedTree (ι i)) (τ : ∀ i, ι i → RootedHypergraph α β) :=
  layers T (height T (order T τ))

/-- The stars argument for *controlled ranks*, with a single local
hypothesis on one node and its immediate children. -/
theorem treeBound (v0 : Visible b0 P) (h : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
    (bd : ∀ i, ∀ u ∈ (T i).edges, (τ i u).roots.length ≤ k)
    (loc : (strata T τ).LocalCost b0 (nodeFamily D ι) (sim (piece H T τ)) (k+2)) :
    Paid b0 D (sim H) := by
  have b : ∀ i, ∀ u ∈ (T i).edges, order T τ i u ≤ k := by
    intro i u e
    rw [order,(h i).isTreeDecomposition.edgeOrder_eq_length_roots e]
    exact bd i u e
  have a := Grove.fixed (R := sim (piece H T τ)) v0 (fun x y => Simulated.trans x y) (linked h) b loc
  exact a.rename (f := fun i : I => (⟨i,(T i).root⟩ : Sigma ι))
    (fun _ _ d => d) (fun _ _ _ _ _ e => at_root h e)

#print axioms linked
#print axioms treeBound

end Grove

end
end SCG.GMT
