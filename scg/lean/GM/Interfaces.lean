import GM.TreeWidth
import GM.Decompose
import GraphMinor.GM20.Section6d

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
variable {θ n : ℕ} {X : PartialPatchwork Ω α β} {G : Patchwork Ω α β}

def Short (θ : ℕ) (X : PartialPatchwork Ω α β) : Prop :=
  IsRootless X ∧ ∀ e ∈ X.G.edgeSet, X.φ e = ⊥ → (X.G.ends e).ncard ≤ θ

omit [Preorder Ω] in
theorem isolated_short {J : Type} [LinearOrder J]
    {lam : Hypergraph α β × Hypergraph α β → J} {𝒯 : Set (Hypergraph α β × Hypergraph α β)}
    {L : Set (RootedHypergraph α β)}
    (r : IsRootless G) (h : HasPlaceHeart (toPartialPatchwork G) L X)
    (a : Isolates G.G.toHypergraph lam θ 𝒯 (rootedLocationToLocation G.G L)) :
    Short θ X := by
  obtain ⟨f,h⟩ := h
  constructor
  · change {v | v ∈ X.G.roots} = ∅
    rw [h.roots_eq]
    exact r
  intro e g t
  rw [h.edgeSet_eq] at g
  rcases g with u|⟨A,v,rfl⟩
  · rw [h.φ_core u] at t
    exact (WithBot.coe_ne_bot t).elim
  rw [h.ends_newEdge v]
  exact (GM20.rootSet_ncard_le_order (h.isRootedLocation.isComplemented v)).trans
    (a.order_lt ⟨A,v,rfl⟩).le

omit [Preorder Ω] in
theorem edge_bound {G : RootedHypergraph α β} (w : TreeWidthLE G n) {e : β}
    (h : e ∈ G.edgeSet) : (G.ends e).ncard ≤ n+1 := by
  obtain ⟨T,τ,d,g⟩ := w
  have he : e ∈ G.toHypergraph.edgeSet := h
  rw [← d.biUnion_eq,Hypergraph.biUnion_edgeSet,Set.mem_iUnion₂] at he
  obtain ⟨u,v,k⟩ := he
  change (G.toHypergraph.ends e).ncard ≤ _
  rw [(d.le u v).ends_eq _ k]
  exact (Set.ncard_le_ncard (fun _ x => (τ u).vertex_mem_of_inc x) (τ u).vertexSet_finite).trans
    (g u v)

def limited (C : Family P (PartialPatchwork Ω α β)) (θ : ℕ) :=
  C.subset (Short θ)

def broaden (C : Family P (PartialPatchwork Ω α β)) (θ : ℕ) :=
  enlarge (limited C θ) (narrow P (3*θ+1))

omit [Preorder Ω] in
theorem broad_short (b : (broaden C θ).on s X) : Short (3*θ+2) X := by
  obtain ⟨A,⟨_,r,u⟩,L,d,⟨f,h⟩,w⟩ := b
  constructor
  · change {v | v ∈ X.G.roots} = ∅
    rw [← h.roots_eq]
    exact r
  intro e m p
  by_cases g : ∃ B ∈ L, e ∈ B.edgeSet
  · obtain ⟨B,k,l⟩ := g
    have q := treeWidthLE_of_hasPatchworkTreeWidthLE (w B k).2
    change (X.G.toHypergraph.ends e).ncard ≤ _
    rw [(d.isComplemented k).le.ends_eq e l]
    exact edge_bound q l
  have t := (mem_rootedLocationCore_edgeSet_iff (G := X.G) (ℒ := L)).mpr
    ⟨m,fun B k l => g ⟨B,k,l⟩⟩
  rw [← h.ends_core t]
  have v := u e (h.edgeSet_eq.symm ▸ Or.inl t) ((h.φ_core t).trans p)
  exact v.trans (by omega)

omit [Preorder Ω] in
theorem broad_roots (s : P.Pt) (X : PartialPatchwork Ω α β)
    (h : (allRoots (broaden C θ)).on s X) : X.G.roots.length ≤ 3*θ+2 := by
  rw [← RootedHypergraph.ncard_rootSet]
  rcases h with a | ⟨U,b,_,e,m,u,_,_,r,_⟩
  · rw [(broad_short a).1, Set.ncard_empty]; omega
  have t : X.G.rootSet = U.G.ends e := by
    change {v | v ∈ X.G.roots} = U.G.ends e
    rw [r,U.μ_set _ m]
  rw [t]
  exact (broad_short b).2 e (U.dom_subset m) u

theorem Controlled.broaden [Infinite β] (c : Controlled b0 C) (θ : ℕ) :
    Controlled b0 (GMT.broaden C θ) :=
  Controlled.enlarge (Controlled.sub (C₁ := limited C θ) c (fun _ _ a => a.1))
    (controlled_width P (3*θ+1))


theorem Guarded.broaden {q : Prop} [Infinite β] (c : Guarded q b0 C) (θ : ℕ) :
    Guarded q b0 (GMT.broaden C θ) :=
  Guarded.enlarge (Guarded.sub (C₁ := limited C θ) c (fun _ _ a => a.1))
    (controlled_width P (3*θ+1))
    (fun _ => (theorem_6_2_proof (3*θ+1)).mono (by rintro _ ⟨_,g⟩; exact g))

theorem wb_broaden (c : WellBehaved (support C)) (θ : ℕ) :
    WellBehaved (support (broaden C θ)) := by
  apply (theorem_6_3_proof c (theorem_6_2_proof (3*θ+1))).mono
  rintro X ⟨s,Y,⟨h,_⟩,L,b,d,g⟩
  exact ⟨Y,⟨s,h⟩,L,b,d,g⟩

#print axioms broad_roots
#print axioms Controlled.broaden

end
end SCG.GMT
