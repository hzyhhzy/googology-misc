import SCGDisc

namespace SCG.Graph
noncomputable section
open Finset SCG.Bit
open scoped Classical Fin.CommRing
variable {V : Type} {G : Graph V} {s t : Set V} {u v w : V} {p q : Dart V}
  {x y : Dart V → Bit}
variable {a b c d : List (Dart V)} {A : Set V} {x' y' : Dart V → Bit}

def backList (G : Graph V) (b : List (Dart V)) := b.reverse.map G.mate

@[simp] theorem mem_backList : p ∈ G.backList b ↔ G.mate p ∈ b := by
  constructor
  · intro h
    obtain ⟨q,u,rfl⟩ := List.mem_map.mp h
    rw [flip_flip]
    exact List.mem_reverse.mp u
  · intro h
    exact List.mem_map.mpr ⟨G.mate p,List.mem_reverse.mpr h,G.flip p⟩

@[simp] theorem back_back (G : Graph V) (b : List (Dart V)) :
    G.backList (G.backList b) = b := by
  simp [backList,← List.map_reverse,List.map_map,Function.comp_def]

theorem Balanced.inter_back (h : G.Balanced s x) (k : G.Balanced s y) (b c : List (Dart V)) :
    inter x y (G.backList b ++ c) = inter x y (b.reverse ++ c) := by
  have ex : x ∘ G.mate = x := funext h.symm
  have ey : y ∘ G.mate = y := funext k.symm
  rw [inter_cat,inter_cat,backList,inter_map,tot_map,ex,ey]

theorem Belt.left (l : G.Belt s (a ++ b)) {p} (h : p ∈ a) : G.Out s p :=
  (l.spec _).mp (List.mem_append_left _ h)
theorem Belt.right (l : G.Belt s (a ++ b)) {p} (h : p ∈ b) : G.Out s p :=
  (l.spec _).mp (List.mem_append_right _ h)

theorem Belt.sew (l : G.Belt s (a ++ b)) (r : G.Belt t (G.backList b ++ c))
    (k : Disjoint s t) (left : ∀ q ∈ a, (G.mate q).1 ∉ t)
    (right : ∀ q ∈ c, (G.mate q).1 ∉ s) : G.Belt (s ∪ t) (a ++ c) := by
  constructor
  · have x := List.nodup_append.mp l.nd
    have y := List.nodup_append.mp r.nd
    exact List.nodup_append.mpr ⟨x.1,y.2.1,fun _ h _ g e =>
      Set.disjoint_left.mp k (l.left h).1 (r.right (e.symm ▸ g)).1⟩
  intro q
  rw [List.mem_append]
  constructor
  · rintro (h|h)
    · have m := l.left h
      exact ⟨Or.inl m.1,fun e => e.elim m.2 (left q h)⟩
    have m := r.right h
    exact ⟨Or.inr m.1,fun e => e.elim (right q h) m.2⟩
  rintro ⟨h|h,g⟩
  · left
    have z := (l.spec q).mpr ⟨h,fun p => g (Or.inl p)⟩
    exact (List.mem_append.mp z).resolve_right fun u =>
      g (Or.inr (r.left (mem_backList.mpr (by rwa [flip_flip]))).1)
  right
  have z := (r.spec q).mpr ⟨h,fun p => g (Or.inr p)⟩
  exact (List.mem_append.mp z).resolve_left fun u => g (Or.inl (l.right (mem_backList.mp u)).1)

variable [Fintype V]

theorem regionSum_union (h : Disjoint s t) (A : Set V) (x : Dart V → Bit) :
    regionSum (s ∪ t) A x = regionSum s A x + regionSum t A x := by
  unfold regionSum
  rw [← sum_union (by
    exact disjoint_left.mpr fun _ a b =>
      Set.disjoint_left.mp h (mem_filter.mp a).2.1 (mem_filter.mp b).2.1)]
  apply sum_congr _ (fun _ _ => rfl)
  ext v
  simp [or_and_right]

theorem Disc.splice_pair (l : G.Disc s (a ++ b)) (r : G.Disc t (G.backList b ++ c))
    (g : G.Balanced (s ∪ t) x) (h : G.Balanced (s ∪ t) y) :
    inter x y (a ++ c) = inter x y (a ++ b) + inter x y (G.backList b ++ c) + dot x y b := by
  have c1 := l.toBelt.zero l.full (g.sub Set.subset_union_left)
  have c2 := r.toBelt.zero r.full (h.sub Set.subset_union_right)
  rw [backList,tot_cat,tot_map,show y ∘ G.mate = y from funext h.symm,← tot_cat] at c2
  rw [g.inter_back h]
  exact Bit.sew c1 c2

theorem Disc.sew (l : G.Disc s (a ++ b)) (r : G.Disc t (G.backList b ++ c))
    (k : Disjoint s t) (left : ∀ q ∈ a, (G.mate q).1 ∉ t)
    (right : ∀ q ∈ c, (G.mate q).1 ∉ s) : G.Disc (s ∪ t) (a ++ c) := by
  refine ⟨l.toBelt.sew r.toBelt k left right,l.full,?_⟩
  intro A x y u v w
  have eq : dot x y b = dot u v b :=
    tot_congr fun _ z => w.product (Or.inl (l.toBelt.right z).1)
  rw [l.splice_pair r w.fst w.snd,l.splice_pair r w.third w.fourth,
    regionSum_union k,← l.pair _ _ _ _ _ (w.sub Set.subset_union_left),
    ← r.pair _ _ _ _ _ (w.sub Set.subset_union_right),eq]
  have e := add_add_add_comm (inter x y (a ++ b) + inter x y (G.backList b ++ c)) (dot u v b)
    (inter u v (a ++ b) + inter u v (G.backList b ++ c)) (dot u v b)
  rw [e,twice,add_zero,add_add_add_comm]

#print axioms Disc.sew

end
end SCG.Graph
