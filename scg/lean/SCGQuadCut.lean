import SCGQuad

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Quad
variable {C : Type} {B : Quad C} {p q : Port C} {u : C}
variable {s : Set (Port C)} {v : C}
def Split (s : Set (Port C)) (x : C) := (∃ i, (x,i) ∈ s) ∧ (∃ i, (x,i) ∉ s)

def acrossSet (B : Quad C) (s : Set (Port C)) := {p ∈ s | B.other p ∉ s}
def whole (s : Set (Port C)) := {x | ∀ i, (x,i) ∈ s}
def inside (s : Set (Port C)) (x : C) := {i | (x,i) ∈ s}

theorem Split.compl (h : Split s u) : Split sᶜ u := by simpa [Split,and_comm] using h

theorem Split.pair (h : Split s u) (B : Quad C) :
    ∃ i j, B.graph.Out s ((u,i),0) ∧ B.graph.Out s ((u,j),1) := by
  obtain ⟨⟨a,x⟩,⟨b,y⟩⟩ := h
  have e : ∃ i, (u,i) ∈ s ∧ (u,Drum.next i) ∉ s := by
    by_contra! no
    exact y (Drum.close_next (P := fun i => (u,i) ∈ s) no a x b)
  have z : ∃ i, (u,i) ∉ s ∧ (u,Drum.next i) ∈ s := by
    by_contra! no
    exact (Drum.close_next (P := fun i => (u,i) ∉ s) no b y a) x
  obtain ⟨i,m,n⟩ := e
  obtain ⟨j,k,l⟩ := z
  exact ⟨i,Drum.next j,⟨m,n⟩,⟨l,by simpa⟩⟩

theorem pure (m : p ∈ s) (h : ¬Split s p.1) : p.1 ∈ whole s :=
  fun _ => by_contradiction fun w => h ⟨⟨p.2,m⟩,⟨_,w⟩⟩

variable [Fintype C]

theorem Split.unique (h : Split s u) (t : Split s v) (l : B.graph.width s ≤ 3) : v = u := by
  by_contra n
  obtain ⟨i,j,a,b⟩ := t.pair B
  obtain ⟨p,q,c,d⟩ := h.pair B
  have k := four_edges a b c d (by simp) (by simp [n]) (by simp [n])
    (by simp [n]) (by simp [n]) (by simp)
  omega

theorem Split.spare (h : Split s u) (l : B.graph.width s ≤ 3) :
    (B.acrossSet s).Subsingleton := by
  intro p hp q hq
  by_contra n
  obtain ⟨i,j,a,b⟩ := h.pair B
  have c : B.graph.Out s (p,2) := hp
  have d : B.graph.Out s (q,2) := hq
  have k := four_edges a b c d (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp [n])
  omega

theorem Split.small (h : Split s u) (l : B.graph.width s ≤ 3)
    (strong : B.Strong) (le : mass (inside s u) ≤ 2) : s.Subsingleton := by
  have z := h.spare l
  let J := univ.filter (· ∈ inside s u)
  let T := J.image (fun i => B.other (u,i))
  have sub : B.rim (whole s) ⊆ univ.filter (· ∈ B.acrossSet s) ∪ T := by
    intro p hp
    obtain ⟨x,y⟩ := mem_rim.mp hp
    have a : p ∈ s := x p.2
    by_cases b : B.other p ∈ s
    · have k : (B.other p).1 = u := h.unique (by_contradiction fun n => y (pure b n)) l
      apply mem_union_right
      have e : (u,(B.other p).2) = B.other p := Prod.ext k.symm rfl
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,show (u,_) ∈ s by rw [e]; exact b⟩,
        by rw [e,B.double]⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a,b⟩)
  have small : B.cost (whole s) ≤ 3 := by
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add (mass.small z) (card_image_le.trans le)
  have n : u ∉ whole s := fun a => h.2.choose_spec (a _)
  have e := (strong _ small).resolve_right (fun e => Set.nonempty_iff_ne_empty.mp ⟨u,n⟩ e)
  have vanish (p) (a : p ∈ s) : p.1 = u :=
    h.unique (by_contradiction fun t => Set.notMem_empty _ (e ▸ pure a t)) l
  have w (p) (a : p ∈ s) : p ∈ B.acrossSet s :=
    ⟨a,fun b => B.across p ((vanish _ b).trans (vanish _ a).symm)⟩
  exact fun _ a _ b => z (w _ a) (w _ b)

#print axioms Split.small

theorem Strong.cyclic (strong : B.Strong) : B.graph.Cyclic := by
  intro s l
  by_cases h : ∃ u, Split s u
  · obtain ⟨u,h⟩ := h
    by_cases le : mass (inside s u) ≤ 2
    · exact Or.inl (h.small l strong le)
    have a := mass.compl (inside s u)
    rw [show Fintype.card Corner = 4 by simp [Corner]] at a
    exact Or.inr (h.compl.small (by simpa) strong (show mass (inside s u)ᶜ ≤ 2 by omega))
  have sub : (B.rim (whole s)).image (fun p => (p,(2 : Slot))) ⊆ B.graph.rim s := by
    intro p m
    obtain ⟨p,k,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := mem_rim.mp k
    exact Graph.mem_rim.mpr ⟨a p.2,fun w => b (pure w (fun e => h ⟨_,e⟩))⟩
  have t := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)] at t
  rcases strong _ (t.trans l) with e|e
  · left
    have u : s = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro p m
      exact Set.notMem_empty _ (e ▸ pure m (fun w => h ⟨_,w⟩))
    rw [u]
    exact Set.subsingleton_empty
  right
  have u : sᶜ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro p m
    exact Set.notMem_empty _ (e ▸ (show p.1 ∈ (whole s)ᶜ from fun w => m (w p.2)))
  rw [u]
  exact Set.subsingleton_empty

#print axioms Strong.cyclic

end Quad

end
end SCG.Graph
