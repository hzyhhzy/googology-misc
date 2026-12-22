import HardyGM.Basic
import GraphMinor.GM19.FeatureLines
import GraphMinor.Surface.Classification

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

omit [T2Space S] in
theorem graph_join {V V' : Set S} {E E' : Set (Set S)} (a : IsGraph V E)
    (b : IsGraph V' E') (d : Disjoint (gr V E) (gr V' E')) :
    IsGraph (V ∪ V') (E ∪ E') := by
  have line {P P' : Set S} {H H' : Set (Set S)} (w : IsGraph P H)
      (h : Disjoint (gr P H) (gr P' H')) {e : Set S} (v : e ∈ H) :
      ∃ u t, u ≠ t ∧ IsLineWithEnds e u t ∧ e ∩ (P ∪ P') = {u,t} := by
    obtain ⟨u,t,n,i,j⟩ := w.edge e v
    refine ⟨u,t,n,i,?_⟩
    have k : Disjoint e P' :=
      h.mono (fun _ m => Or.inr ⟨_,v,m⟩) subset_union_left
    rw [inter_union_distrib_left,j,disjoint_iff_inter_eq_empty.mp k,union_empty]
  refine ⟨a.fin.union b.fin,a.fine.union b.fine,?_,?_⟩
  · rintro e (k|k)
    · exact line a d k
    rw [union_comm V]
    exact line b d.symm k
  rintro e (h|h) t (k|k) u
  · exact (a.disj _ h _ k u).trans subset_union_left
  · exact fun _ g => (disjoint_left.mp d (Or.inr ⟨e,h,g.1⟩) (Or.inr ⟨t,k,g.2⟩)).elim
  · exact fun _ g => (disjoint_left.mp d (Or.inr ⟨t,k,g.2⟩) (Or.inr ⟨e,h,g.1⟩)).elim
  exact (b.disj _ h _ k u).trans subset_union_right

theorem circle_graph {C : Set S} (h : IsOArc C) :
    ∃ (V : Set S) (E : Set (Set S)), IsGraph V E ∧ V ⊆ ⋃₀ E ∧ ⋃₀ E = C ∧ E.ncard ≤ 2 := by
  obtain ⟨x,y,z,hx,hy,_,ne,_,_⟩ := h.exists_three
  obtain ⟨A,B,p,q,u,v⟩ := h.lines hx hy ne
  have e {L : Set S} (l : IsLineWithEnds L x y) : {x,y} ⊆ L :=
    pair_subset l.left_mem l.right_mem
  refine ⟨{x,y},{A,B},⟨by simp,by simp,?_,?_⟩,?_,?_,?_⟩
  · rintro _ (rfl|rfl)
    · exact ⟨_,_,ne,p,inter_eq_self_of_subset_right (e p)⟩
    exact ⟨_,_,ne,q,inter_eq_self_of_subset_right (e q)⟩
  · rintro _ (rfl|rfl) _ (rfl|rfl) h₀
    · exact (h₀ rfl).elim
    · exact v.le
    · rw [inter_comm,v]
    exact (h₀ rfl).elim
  · exact (e p).trans (subset_sUnion_of_mem (mem_insert _ _))
  · rwa [sUnion_insert,sUnion_singleton]
  by_cases t : A = B
  · simp [t]
  exact (ncard_pair t).le

theorem cuff_graph (hS : IsSurface S) :
    ∃ (V : Set S) (E : Set (Set S)), IsGraph V E ∧ V ⊆ ⋃₀ E ∧
      ⋃₀ E = bd S ∧ E.ncard ≤ 2*(cuffs S).ncard := by
  have key : ∀ T : Set (Set S), T.Finite → T ⊆ cuffs S →
      ∃ (V : Set S) (E : Set (Set S)), IsGraph V E ∧ V ⊆ ⋃₀ E ∧
        ⋃₀ E = ⋃₀ T ∧ E.ncard ≤ 2*T.ncard := by
    intro T hT
    induction T,hT using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨∅,∅,isGraph_empty,by simp,rfl,by simp⟩
    | @insert C T hc ht ih =>
      intro h
      obtain ⟨V,E,g,l,t,m⟩ := ih ((subset_insert ..).trans h)
      have p := h (mem_insert _ _)
      obtain ⟨U,F,j,k,u,v⟩ := circle_graph ((cuff_statement S hS).2.2 C p)
      have d : Disjoint (gr U F) (gr V E) := by
        rw [gr,gr,union_eq_right.mpr k,union_eq_right.mpr l,t,u]
        refine disjoint_left.mpr ?_
        rintro _ h₁ ⟨A,i,h₂⟩
        exact disjoint_left.mp (cuffs_disjoint p (h (Or.inr i)) (fun z => hc (z ▸ i))) h₁ h₂
      refine ⟨_,_,graph_join j g d,?_,?_,?_⟩
      · rw [sUnion_union]
        exact union_subset_union k l
      · rw [sUnion_union,sUnion_insert,t,u]
      rw [ncard_insert_of_notMem hc ht]
      exact (ncard_union_le _ _).trans (by omega)
  obtain ⟨V,E,g,l,u,k⟩ := key _ (cuff_statement S hS).2.1 subset_rfl
  exact ⟨V,E,g,l,u.trans sUnion_cuffs,k⟩

#print axioms cuff_graph

end Rates.Features
end
end SCG.Hardy
