import HardyGM.ForestFee

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT
open TreesOf
namespace Rotated
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

variable
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


variable {rot : Motion Ω}

open Costs
variable {F : Fare} {orig : Origin P Ω} {cond : Prop} {C : Roster P (PartialPatchwork Ω α β)}
  {Y : Family P (Stamped Ω)} {cost : Stamped Ω → ℕ} {z : I → ℕ}


variable [Infinite β] [∀ i, Fintype (ι i)]
  {S : ∀ i, SimpleGraph (ι i)} {σ : ∀ i, ι i → Hypergraph α β}


def rotundRate (F : Fare) (k : ℕ) := forest (eitherRoot F) (k+2)

theorem rooted (pres : ∀ x, ∃ s, D.on s x)
    (cr : rot.Compatible (· ≤ ·)) (hz : cond → WellQuasiOrderedLE Ω)
    (wb : cond → WellBehaved (support C.all)) (o : Price orig rot C cond F)
    (h : Ready (rotundRate F k) P M w c) (act : Active orig.credit w c i)
    (a : Budgeted w c H D M i Y cost ((rotundRate F k).initial w.top) time L z)
    (src : Carried orig (OrderIso.refl Ω).toOrderEmbedding H D M time L z)
    (bound : ∀ s X, (allRoots C.all).on s X → X.G.roots.length ≤ k)
    (root : ∀ i, IsRootless (H i))
    (proper : ∀ i, IsProper (H i).G.toHypergraph (S i) (σ i))
    (pieces : ∀ s i, D.on s i → ∀ v X,
      IsPiece (toPartialPatchwork (H i)) (S i) (σ i) v X → (C.part (time i) (z i) (L i)).on s X)
    (allT : ∀ i, (T i).verts = Finset.univ)
    (eqS : ∀ i, arborescenceUnderlying (T i) = S i)
    (dec : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
    (eqσ : ∀ i v, (τ i v).toHypergraph = σ i v) :
    Posted w c D (Records (rot.sim H) time) M (i+(rotundRate F k).steps)
      (priceBy (rotundRate F k) z L) := by
  have claim := fun s i (d : D.on s i) =>
    lemma_6_6_claim_1 (𝒞 := {X | (C.part (time i) (z i) (L i)).on s X}) (root i) (proper i) (allT i)
      (eqS i) (dec i) (eqσ i) (pieces s i d)
  have bd : ∀ i, ∀ v ∈ (T i).edges, (τ i v).roots.length ≤ k := by
    intro i v _
    obtain ⟨s,d⟩ := pres i
    obtain ⟨X,g,_,_,⟨_,h⟩,_⟩ := claim s i d v
    have e : X.G.roots = (τ i v).roots := h.roots_eq
    rw [← e]
    exact bound s X (C.allRoots.forget g)
  have b : ∀ i, ∀ v ∈ (T i).edges, Grove.order T τ i v ≤ k := by
    intro i v e
    rw [Grove.order,(dec i).isTreeDecomposition.edgeOrder_eq_length_roots e]
    exact bd i _ e
  refine forest_post dec (fun x => Grove.height_le b x.1 x.2) cr hz ?_ o.allRoots h act a src ?_
  · exact fun u => Grove.all_nodes (hz u) (wb u) root proper
      (fun i p X e => ⟨_,C.forget (pieces _ i (pres i).choose_spec p X e)⟩) allT eqS dec eqσ bd
  intro s i d x
  obtain ⟨X,g,A,_,⟨f,r⟩,u⟩ := claim s i d x
  refine ⟨⟨⟨i,x⟩,X,A,f,r,?_⟩,rfl,g⟩
  intro B m
  obtain ⟨y,k,t⟩ := u B m
  exact ⟨⟨i,y⟩,Grove.Child.atTree k,t⟩

theorem rotund (pres : ∀ x, ∃ s, D.on s x)
    (cr : rot.Compatible (· ≤ ·)) (hz : cond → WellQuasiOrderedLE Ω)
    (wb : cond → WellBehaved (support C.all)) (o : Price orig rot C cond F)
    (h : Ready (rotundRate F k) P M w c) (act : Active orig.credit w c i)
    (a : Budgeted w c H D M i Y cost ((rotundRate F k).initial w.top) time L z)
    (src : Carried orig (OrderIso.refl Ω).toOrderEmbedding H D M time L z)
    (bound : ∀ s X, (allRoots C.all).on s X → X.G.roots.length ≤ k)
    (root : ∀ i, IsRootless (H i)) (rob : ∀ i, (H i).IsRobust)
    (td : ∀ i, GM10.IsTreeDecomposition (H i).G.toHypergraph (S i) (σ i))
    (r : ∀ i, GM18.IsRotund (H i).G.toHypergraph (S i) (σ i))
    (proper : ∀ i, IsProper (H i).G.toHypergraph (S i) (σ i))
    (pieces : ∀ s i, D.on s i → ∀ v X,
      IsPiece (toPartialPatchwork (H i)) (S i) (σ i) v X → (C.part (time i) (z i) (L i)).on s X) :
    Posted w c D (Records (rot.sim H) time) M (i+(rotundRate F k).steps)
      (priceBy (rotundRate F k) z L) := by
  choose T τ v e d g using fun i => Grove.orient (root i) (rob i) (td i) (r i)
  exact rooted pres cr hz wb o h act a src bound root proper pieces v e d g

end Rotated
#print axioms Rotated.rotund
end
end SCG.Hardy
