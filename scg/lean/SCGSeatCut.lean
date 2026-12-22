import SCGSeat

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Seat
variable {T : Type} {P : Seat G T} {p q : Dart V} {i j : T} {b c : Bool}
variable {s : Set P.Pt}

theorem crossing (h : G.Out (Sum.inl ⁻¹' s) p) :
    ∃ q, P.graph.Out s q ∧ (q = P.old p ∨ ∃ i b, q = P.endAt i b ∧ p = P.edge i (!b)) := by
  by_cases v : P.Free p
  · exact ⟨P.old p,⟨h.1,by change (P.mate (P.old p)).1 ∉ s; rw [normal v]; exact h.2⟩,Or.inl rfl⟩
  unfold Free at v
  push Not at v
  obtain ⟨i,b,rfl⟩ := v
  by_cases m : Sum.inr i ∈ s
  · refine ⟨P.endAt i (!b),⟨m,?_⟩,Or.inr ⟨_,_,rfl,by simp⟩⟩
    change (P.mate (P.endAt i (!b))).1 ∉ s
    rw [entry,← P.flip]
    exact h.2
  refine ⟨P.old (P.edge i b),⟨h.1,?_⟩,Or.inl rfl⟩
  change (P.mate (P.old (P.edge i b))).1 ∉ s
  rw [special]
  exact m

variable [Fintype V] [Fintype T]

theorem width (P : Seat G T) (s : Set P.Pt) :
    G.width (Sum.inl ⁻¹' s) ≤ P.graph.width s := by
  choose q u v using fun p : G.Crossing (Sum.inl ⁻¹' s) => crossing (P := P) p.property
  let f : G.Crossing (Sum.inl ⁻¹' s) → P.graph.Crossing s := fun i => ⟨q i,u i⟩
  rw [← crossing_card,← crossing_card]
  apply Fintype.card_le_of_injective f
  intro i j h
  have eq : q i = q j := congrArg Subtype.val h
  apply Subtype.ext
  rcases v i with x|⟨a,b,x,y⟩ <;> rcases v j with z|⟨c,d,z,w⟩ <;> rw [x,z] at eq
  · exact P.old_inj eq
  · cases eq
  · cases eq
  obtain ⟨rfl,rfl⟩ := end_inj eq
  exact y.trans w.symm

#print axioms width
end Seat

/-- Count only outgoing edges based in the specified part. -/
def localCost [Fintype V] (G : Graph V) (s u : Set V) :=
  ((G.rim s).filter (fun p => p.1 ∈ u)).card

variable [Fintype V] [Fintype W]

theorem local_le (G : Graph V) (s u : Set V) : G.localCost s u ≤ G.width s :=
  card_le_card (filter_subset _ _)

theorem local_disjoint {s u v : Set V} (d : Disjoint u v) :
    G.localCost s u + G.localCost s v ≤ G.width s := by
  unfold localCost
  rw [← card_union_of_disjoint (by
    exact disjoint_left.mpr fun _ a b =>
      Set.disjoint_left.mp d (mem_filter.mp a).2 (mem_filter.mp b).2)]
  exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))

theorem View.local_le (a : View G H f) (s : Set W) :
    G.width (f ⁻¹' s) ≤ H.localCost s (Set.range f) := by
  apply card_le_card_of_injOn (liftDart f)
  · intro p m
    have h := mem_rim.mp m
    simp only [mem_coe,mem_filter,mem_rim]
    refine ⟨⟨h.1,?_⟩,⟨p.1,rfl⟩⟩
    rw [a.follow p h.used]
    exact h.2
  exact (liftDart_inj a.inj).injOn

theorem View.pull (a : View G H f) (s : Set W) :
    G.width (f ⁻¹' s) ≤ H.width s :=
  (a.local_le s).trans (Graph.local_le ..)

namespace Seat
variable {T : Type} [Fintype T] {P : Seat G T} {a : P.Pt → W}

theorem bound (h : View P.graph H a) (s : Set W) :
    G.width ((a ∘ Sum.inl) ⁻¹' s) ≤ H.localCost s (Set.range a) :=
  (P.width (a ⁻¹' s)).trans (h.local_le s)

theorem cyclic (h : View P.graph H a) (c : G.Cyclic) {s : Set W} (k : H.width s ≤ 3) :
    ((a ∘ Sum.inl) ⁻¹' s).Subsingleton ∨ ((a ∘ Sum.inl) ⁻¹' s)ᶜ.Subsingleton :=
  c _ ((P.width _).trans ((h.pull _).trans k))

#print axioms cyclic

end Seat

end
end SCG.Graph
