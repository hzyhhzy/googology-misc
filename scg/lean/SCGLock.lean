import SCGView

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
variable {X : Type} {D : Graph X} {a : X → V} {b : X → W} {s : Set X}
  {k : ℕ}

variable [Fintype V]

/-- If two cuts agree on their boundary with at most one spare
edge each, a vertex cannot be lost on one side. -/
theorem lock {A T : Set V} (h : G.Linked 3) (B : Finset (Dart V))
    (left : B ⊆ G.rim A) (right : B ⊆ G.rim T)
    (l : G.width A ≤ B.card+1) (r : G.width T ≤ B.card+1)
    (w : ∃ v, v ∉ A \ T) : A ⊆ T := by
  have g : G.rim (A \ T) ⊆ (G.rim A \ B) ∪ (G.rim T \ B).image G.mate := by
    intro p m
    obtain ⟨⟨u,v⟩,z⟩ := mem_rim.mp m
    by_cases e : (G.mate p).1 ∈ A
    · have k : (G.mate p).1 ∈ T := by_contradiction fun no => z ⟨e,no⟩
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨G.mate p,mem_sdiff.mpr ⟨mem_rim.mpr ⟨k,by rwa [flip_flip]⟩,?_⟩,G.flip p⟩
      intro b
      have t := (mem_rim.mp (left b)).2
      rw [flip_flip] at t
      exact t u
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_rim.mpr ⟨u,e⟩,fun t => v (mem_rim.mp (right t)).1⟩)
  have t : G.width (A \ T) ≤ (G.rim A \ B).card + (G.rim T \ B).card :=
    (card_le_card g).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [card_sdiff_of_subset left,card_sdiff_of_subset right] at t
  obtain ⟨v,u⟩ := w
  intro x hx
  by_contra n
  have ll := h.side (s := A \ T) (x := x) ⟨hx,n⟩ u
  unfold width at l r
  omega

def Aligned (D : Graph X) (f : V → W) (a : X → V) (b : X → W) (s : Set X) :=
  ∀ p, D.Out s p → f (a p.1) = b p.1 ∧ f (a (D.mate p).1) = b (D.mate p).1

variable [Fintype W] [Fintype X]

theorem View.confine (g : View D G a) (h : View D H b) (m : Routing G H f)
    (link : G.Linked 3) (u : SingleGap D s) (z : Aligned D f a b s)
    (fixed : ∃ x, f (a x) = b x) : Set.MapsTo f (a '' s) (b '' s) := by
  let B := boundary D a s
  have l : B ⊆ G.rim (a '' s) := fun _ q => mem_rim.mpr (g.genuine q)
  have r : B ⊆ G.rim (f ⁻¹' (b '' s)) := by
    intro p q
    obtain ⟨p,v,rfl⟩ := mem_image.mp q
    have k := mem_rim.mp v
    obtain ⟨x,y⟩ := z p k
    refine mem_rim.mpr ⟨⟨_,k.1,x.symm⟩,?_⟩
    rw [g.follow p k.used]
    rintro ⟨w,hw,e⟩
    exact k.2 (h.inj (e.trans y) ▸ hw)
  refine lock link B l r ?_ ?_ ?_
  · rw [show B.card = D.width s from g.size s]
    exact g.width u
  · rw [show B.card = D.width s from g.size s]
    exact (m.width_le _).trans (h.width u)
  obtain ⟨x,j⟩ := fixed
  refine ⟨a x,?_⟩
  rintro ⟨⟨y,p,t⟩,n⟩
  exact n ⟨x,g.inj t ▸ p,j.symm⟩

#print axioms View.confine

end
end SCG.Graph
