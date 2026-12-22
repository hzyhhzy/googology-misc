import HardyGM.Fan

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Polygon
open GraphMinor GraphMinor.Surface Set Topology Metric

variable {X : Type} [TopologicalSpace X] [T2Space X]
    {V W D F : Set X} {E : Set (Set X)}

structure Slice (D V W : Set X) (E : Set (Set X)) (c : X) (L H : Set (Set X)) : Prop where
  rim : Rim D V W E
  inner : c ∈ discInt D
  fan : IsChordFan D (insert c V) L H
  length : L.ncard = V.ncard
  count : H.ncard = V.ncard
  graph : IsGraph (insert c V) (E ∪ L)
  tips : ∀ e ∈ L, ∃ p ∈ V, e ∩ discBd D = {p}
  unique : ∀ e ∈ E ∪ L, (e ∩ W).Subsingleton

theorem Rim.slice (r : Rim D V W E) :
    ∃ (c : X) (L H : Set (Set X)), Slice D V W E c L H := by
  obtain ⟨a,ha,b,hb,ne⟩ := r.two
  obtain ⟨c,L,H,hc,hf,hl,hn,hp,hq⟩ := exists_cone r.disc r.graph.fin r.vertices ha hb ne
  have old {e} (h : e ∈ E) : e ⊆ discBd D := r.cover ▸ subset_sUnion_of_mem h
  have hit {e} (h : e ∈ L) : ∃ p ∈ V, e ∩ discBd D = {p} :=
    let ⟨p,hp',_,he⟩ := hp e h;⟨p,hp',he⟩
  have mix {e f} (h : e ∈ E) (k : f ∈ L) : e ∩ f ⊆ insert c V := by
    obtain ⟨p,u,w⟩ := hit k
    intro z hz
    have : z ∈ f ∩ discBd D := ⟨hz.2,old h hz.1⟩
    rw [w] at this
    exact Or.inr ((mem_singleton_iff.mp this).symm ▸ u)
  refine ⟨c,L,H,r,hc,hf,hl,hn,?_,fun _ h => hit h,?_⟩
  · refine ⟨r.graph.fin.insert _,r.graph.fine.union hf.finL,?_,?_⟩
    · rintro e (h|h)
      · obtain ⟨u,v,t,w,m⟩ := r.graph.edge e h
        refine ⟨u,v,t,w,?_⟩
        rw [←m]
        ext z
        constructor
        · rintro ⟨i,rfl|j⟩
          · exact absurd (old h i) hc.2
          exact ⟨i,j⟩
        exact fun i => ⟨i.1,.inr i.2⟩
      obtain ⟨p,m,n,t⟩ := hp e h
      refine ⟨c,p,fun eq => hc.2 (eq ▸ r.vertices m),n,?_⟩
      ext z
      constructor
      · rintro ⟨i,rfl|j⟩
        · exact Or.inl rfl
        have w : z ∈ e ∩ discBd D := ⟨i,r.vertices j⟩
        rw [t] at w
        exact Or.inr w
      rintro (rfl|rfl)
      · exact ⟨n.left_mem,.inl rfl⟩
      exact ⟨n.right_mem,.inr m⟩
    rintro e (h|h) f (k|k) t
    · exact (r.graph.disj e h f k t).trans (subset_insert ..)
    · exact mix h k
    · rw [inter_comm]
      exact mix k h
    rw [hq e h f k t]
    exact singleton_subset_iff.mpr (Or.inl rfl)
  rintro e (h|h)
  · exact r.lonely e h
  obtain ⟨p,_,t⟩ := hit h
  have s : e ∩ W ⊆ e ∩ discBd D := inter_subset_inter_right _ (r.corners.trans r.vertices)
  rw [t] at s
  exact fun _ i _ j => subsingleton_singleton (s i) (s j)

namespace Slice
variable {c : X} {L H : Set (Set X)} (s : Slice D V W E c L H)
include s

theorem lonely (h : F ∈ H) : (F ∩ W).Subsingleton := by
  let Q := insert c V
  have u : discBd F ⊆ ⋃₀ (E ∪ L) := by
    rw [sUnion_union,s.rim.cover]
    exact s.fan.bd F h
  have j : F ∩ W ⊆ discBd F ∩ Q := by
    rintro x ⟨p,q⟩
    have m := s.rim.corners q
    refine ⟨?_,Or.inr m⟩
    by_contra a
    exact disjoint_left.mp (s.fan.int F h) ⟨p,a⟩ (Or.inl (s.rim.vertices m))
  have count : (discBd F ∩ Q).ncard ≤ 3 :=
    (ncard_le_ncard (inter_subset_inter_left _ (discBd_subset F))
      (s.graph.fin.inter_of_right F)).trans (s.fan.three F h).le
  intro x hx y hy
  by_contra ne
  obtain ⟨e,m,p,q⟩ := marked_common_edge s.graph (s.fan.disc F h).isOArc_discBd
    u count (j hx) (j hy) ne
  exact ne (s.unique e m ⟨p,hx.2⟩ ⟨q,hy.2⟩)

omit [T2Space X]

theorem points : insert c V ⊆ D := insert_subset s.inner.1
  (s.rim.vertices.trans (discBd_subset _))

theorem lines {e} (h : e ∈ E ∪ L) : e ⊆ D := by
  rcases h with p|p
  · exact ((show e ⊆ discBd D from s.rim.cover ▸ subset_sUnion_of_mem p)).trans
      (discBd_subset _)
  exact s.fan.subL e p

theorem free {e} (h : e ∈ L) {x} (p : x ∈ e) (a : x ∉ insert c V) : x ∈ discInt D := by
  obtain ⟨q,b,z⟩ := s.tips e h
  refine ⟨s.fan.subL e h p,fun k => ?_⟩
  have j : x ∈ e ∩ discBd D := ⟨p,k⟩
  rw [z] at j
  exact a (Or.inr ((mem_singleton_iff.mp j).symm ▸ b))

end Slice

#print axioms Rim.slice
#print axioms Slice.lonely
end Rates.Polygon
end
end SCG.Hardy
