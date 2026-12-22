import HardyGM.Compress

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

open GraphMinor Set
namespace Pieces
variable {α β : Type} {G X Y : RootedHypergraph α β}

def all (G : RootedHypergraph α β) :=
  {X : RootedHypergraph α β | X.toHypergraph ≤ G.toHypergraph}

def capacity (G : RootedHypergraph α β) :=
  2^(G.vertexSet.ncard+G.edgeSet.ncard+G.vertexSet.ncard*G.vertexSet.ncard)

def table (G : RootedHypergraph α β) :=
  (G.vertexSet,G.edgeSet,{p : ℕ × α | G.roots[p.1]? = some p.2})

def space (G : RootedHypergraph α β) :=
  (𝒫 G.vertexSet) ×ˢ (𝒫 G.edgeSet) ×ˢ
    (𝒫 (((Finset.range G.vertexSet.ncard : Finset ℕ) : Set ℕ) ×ˢ G.vertexSet))

theorem valid (X : RootedHypergraph α β) (h : X ∈ all G) : table X ∈ space G := by
  change X.toHypergraph.IsSubhypergraph G.toHypergraph at h
  refine ⟨h.vertexSet_subset,h.edgeSet_subset,?_⟩
  rintro ⟨i,v⟩ (m : X.roots[i]? = some v)
  have a : X.roots.length ≤ G.vertexSet.ncard := by
    rw [← RootedHypergraph.ncard_rootSet]
    exact ncard_le_ncard (fun w b => h.vertexSet_subset (X.roots_subset w b)) G.vertexSet_finite
  exact ⟨Finset.mem_range.mpr (((List.getElem?_eq_some_iff.mp m).choose).trans_le a),
    h.vertexSet_subset (X.roots_subset _ (List.mem_of_getElem? m))⟩

theorem same (x : X ∈ all G) (y : Y ∈ all G) (h : table X = table Y) : X = Y := by
  change X.toHypergraph.IsSubhypergraph G.toHypergraph at x
  change Y.toHypergraph.IsSubhypergraph G.toHypergraph at y
  have v : X.vertexSet = Y.vertexSet := congrArg Prod.fst h
  have e : X.edgeSet = Y.edgeSet := congrArg (fun u => u.2.1) h
  refine RootedHypergraph.ext (le_antisymm ?_ ?_) ?_
  · exact Hypergraph.IsSubhypergraph.mk v.subset e.subset
      (fun t m => (y.ends_eq t (e.subset m)).symm.trans (x.ends_eq t m))
  · exact Hypergraph.IsSubhypergraph.mk v.symm.subset e.symm.subset
      (fun t m => (x.ends_eq t (e.symm.subset m)).symm.trans (y.ends_eq t m))
  exact List.ext_getElem? (fun i => Option.ext (fun a => Set.ext_iff.mp
    (congrArg (fun u => u.2.2) h) (i,a)))

theorem space_finite (G : RootedHypergraph α β) : (space G).Finite :=
  G.vertexSet_finite.powerset.prod (G.edgeSet_finite.powerset.prod
    (((Finset.range _).finite_toSet.prod G.vertexSet_finite).powerset))

theorem finite (G : RootedHypergraph α β) : (all G).Finite :=
  ((space_finite G).subset (image_subset_iff.mpr (fun x h => valid x h))).of_finite_image
    (fun _ h _ k => same h k)

theorem count (G : RootedHypergraph α β) : (all G).ncard ≤ capacity G := by
  refine (ncard_le_ncard_of_injOn table (fun X h => valid X h)
    (fun _ h _ k => same h k) (space_finite G)).trans ?_
  unfold space capacity
  rw [ncard_prod,ncard_prod,ncard_powerset _ G.vertexSet_finite,
    ncard_powerset _ G.edgeSet_finite,
    ncard_powerset _ ((Finset.range _).finite_toSet.prod G.vertexSet_finite),
    ncard_prod,ncard_coe_finset,Finset.card_range,Nat.pow_add,Nat.pow_add,Nat.mul_assoc]

end Pieces

#print axioms Pieces.finite
#print axioms Pieces.count

end
end SCG.Hardy
