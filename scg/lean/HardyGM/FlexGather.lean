import HardyGM.FlexDomain
import GM.MarkedCells

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

variable {θ K p : ℕ} {S : Set GradedSurface}

def gathered (S : Set GradedSurface) (θ K z : ℕ) : Set (Form α β) :=
  {W ∈ ⋃ X ∈ S, SurfaceSet X (2*θ+K) |
    W.base.G.vertexSet.ncard ≤ z ∧ W.base.G.edgeSet.ncard ≤ z ∧
    W.base.G.roots.length ≤ θ ∧ ∀ e ∈ W.base.dom, (W.base.μ e).length ≤ θ}

theorem gathered_mono : Monotone (gathered (α := α) (β := β) S θ K) := by
  rintro a b e W ⟨m,u,v,q⟩
  exact ⟨m,u.trans e,v.trans e,q⟩

theorem gathered_rated (f : S.Finite) :
    Rated (⋃ z, gathered (α := α) (β := β) S θ K z) := by
  refine (Marked.types f (2*θ+K)).mono ?_
  intro W m
  exact (mem_iUnion.mp m).choose_spec.1

theorem gathered_test (v : allowance θ ≤ k)
    (h : Test (gathered (α := α) (β := β) S θ K) k (exceptions θ) F) :
    Test (result (gathered (α := α) (β := β) S θ K) θ) k 0 (planFee k θ F) :=
  plan_test (fun _ _ w => w.2.2.2.2) (fun _ _ w => w.2.2.2.1) v h

open Cells
theorem gathered_at (shell : Shells p θ S) (x : LargeCore p)
    {z : ℕ} {Hot : Set (Option ℕ)} (size : Within (plain x).G z)
    (cold : ((plain x).G.edgeSet \ Hot).ncard ≤ K) :
    AtOrder (gathered S θ K z) θ (plain x) Hot := by
  intro 𝒯 t
  obtain ⟨W,w,k,L,m,⟨X,v,b⟩,l⟩ := shell x θ 𝒯 t le_rfl
  obtain ⟨P',⟨q,r⟩,s⟩ := to_hull b
  have o := GM10.theorem_6_2_proof t w k
  have d := thin (x := x) ((plain x).G.vertexSet_finite.subset w) r.isRootedLocation o l
  obtain ⟨B,y,lit⟩ := mark_heart m d r s k cold
  obtain ⟨e,h,_⟩ := id lit
  have a := heart_size (size.slash W) h
  refine ⟨W,w,k,L,m,l,B,⟨mem_iUnion₂.mpr ⟨X,v,y⟩,a.1,a.2,?_,?_⟩,lit⟩
  · obtain ⟨Γ,_,b,_⟩ := y
    rw [b.roots_nil]
    exact Nat.zero_le _
  intro u b
  have g := B.base.dom_subset b
  rw [h.edgeSet_eq_image m] at g
  obtain ⟨C,hC,rfl⟩ := g
  rw [h.μ_newEdge hC,← RootedHypergraph.ncard_rootSet]
  exact (GM20.rootSet_ncard_le_order (h.isRootedLocation.isComplemented hC)).trans
    ((o.order_lt (l.1 ⟨C,hC,rfl⟩)).le.trans (Nat.sub_le ..))

#print axioms gathered_test
#print axioms gathered_at

end Flex
end
end SCG.Hardy
