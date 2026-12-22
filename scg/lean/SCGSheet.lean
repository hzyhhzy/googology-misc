import SCGSew

namespace SCG.Graph
noncomputable section
open Finset SCG.Bit
open scoped Classical Fin.CommRing
variable {V : Type} {G : Graph V} {s t : Set V} {u v w : V} {p q : Dart V}
  {x y : Dart V → Bit}
variable [Fintype V] {a b c d : List (Dart V)} {A : Set V} {x' y' : Dart V → Bit}


/-- A disk with some edges cut open. Both ends of an internal edge
may still occur among the exposed darts during assembly. -/
structure Sheet (G : Graph V) (s : Set V) (a : List (Dart V)) : Prop where
  full : G.Full
  nd : a.Nodup
  src : ∀ p ∈ a, p.1 ∈ s
  out : ∀ p, G.Out s p → p ∈ a
  zero : ∀ {x}, G.Balanced s x → tot x a = 0
  pair : ∀ A x y x' y', G.Test s A x y x' y' →
    inter x y a + inter x' y' a = regionSum s A (x*y)

theorem Disc.sheet (h : G.Disc s a) : G.Sheet s a :=
  ⟨h.full,h.nd,fun _ w => ((h.spec _).mp w).1,fun _ => (h.spec _).mpr,
    h.toBelt.zero h.full,h.pair⟩

namespace Sheet

theorem finish (h : G.Sheet s a) (k : ∀ p ∈ a, (G.mate p).1 ∉ s) : G.Disc s a :=
  ⟨⟨h.nd,fun p => ⟨fun w => ⟨h.src p w,k p w⟩,h.out p⟩⟩,h.full,h.pair⟩

theorem rotate (h : G.Sheet s (a ++ b)) : G.Sheet s (b ++ a) := by
  have e (p : Dart V) : p ∈ b ++ a ↔ p ∈ a ++ b := by simp [or_comm]
  refine ⟨h.full,by rw [List.nodup_append_comm]; exact h.nd,fun _ w => h.src _ ((e _).mp w),
    fun _ w => (e _).mpr (h.out _ w),?_,?_⟩
  · intro x k
    simpa [add_comm] using h.zero k
  intro A x y x' y' k
  rw [← Bit.rotate (h.zero k.fst) (h.zero k.snd),
    ← Bit.rotate (h.zero k.third) (h.zero k.fourth)]
  exact h.pair _ _ _ _ _ k

theorem left (h : G.Sheet s (a ++ b)) {p} (k : p ∈ a) : p.1 ∈ s :=
  h.src _ (List.mem_append_left _ k)

theorem right (h : G.Sheet s (a ++ b)) {p} (k : p ∈ b) : p.1 ∈ s :=
  h.src _ (List.mem_append_right _ k)

theorem splice_pair (l : G.Sheet s (a ++ b)) (r : G.Sheet t (G.backList b ++ c))
    (g : G.Balanced (s ∪ t) x) (h : G.Balanced (s ∪ t) y) :
    inter x y (a ++ c) = inter x y (a ++ b) + inter x y (G.backList b ++ c) + dot x y b := by
  have c1 := l.zero (g.sub Set.subset_union_left)
  have c2 := r.zero (h.sub Set.subset_union_right)
  rw [backList,tot_cat,tot_map,show y ∘ G.mate = y from funext h.symm,← tot_cat] at c2
  rw [g.inter_back h]
  exact Bit.sew c1 c2

theorem sew (l : G.Sheet s (a ++ b)) (r : G.Sheet t (G.backList b ++ c))
    (k : Disjoint s t) : G.Sheet (s ∪ t) (a ++ c) := by
  refine ⟨l.full,?_,?_,?_,?_,?_⟩
  · have x := List.nodup_append.mp l.nd
    have y := List.nodup_append.mp r.nd
    exact List.nodup_append.mpr ⟨x.1,y.2.1,fun _ h _ g e =>
      Set.disjoint_left.mp k (l.left h) (r.right (e.symm ▸ g))⟩
  · intro p hp
    exact (List.mem_append.mp hp).imp (fun w => l.left w) (fun w => r.right w)
  · rintro p ⟨h|h,g⟩
    · apply List.mem_append_left
      have z := l.out p ⟨h,fun e => g (Or.inl e)⟩
      exact (List.mem_append.mp z).resolve_right fun u =>
        g (Or.inr (r.left (mem_backList.mpr (by rwa [flip_flip]))))
    apply List.mem_append_right
    have z := r.out p ⟨h,fun e => g (Or.inr e)⟩
    exact (List.mem_append.mp z).resolve_left fun u => g (Or.inl (l.right (mem_backList.mp u)))
  · intro x w
    have u := l.zero (w.sub Set.subset_union_left)
    have v := r.zero (w.sub Set.subset_union_right)
    rw [tot_cat,Bit.right] at u
    rw [tot_cat,backList,tot_map,show x ∘ G.mate = x from funext w.symm,tot_reverse] at v
    rwa [tot_cat,u]
  intro A x y u v w
  have eq : dot x y b = dot u v b :=
    tot_congr fun _ z => w.product (Or.inl (l.right z))
  rw [l.splice_pair r w.fst w.snd,l.splice_pair r w.third w.fourth,
    regionSum_union k,← l.pair _ _ _ _ _ (w.sub Set.subset_union_left),
    ← r.pair _ _ _ _ _ (w.sub Set.subset_union_right),eq]
  have e := add_add_add_comm (inter x y (a ++ b) + inter x y (G.backList b ++ c)) (dot u v b)
    (inter u v (a ++ b) + inter u v (G.backList b ++ c)) (dot u v b)
  rw [e,twice,add_zero,add_add_add_comm]

#print axioms sew
end Sheet

end
end SCG.Graph
