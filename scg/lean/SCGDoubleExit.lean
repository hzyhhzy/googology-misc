import SCGCubicCore

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
def TwiceIn (G : Graph V) (s : Set V) (x : V) :=
  ∃ p q, p ≠ q ∧ p.1 = x ∧ q.1 = x ∧ (G.mate p).1 ∈ s ∧ (G.mate q).1 ∈ s

theorem TwiceIn.same (h : G.TwiceIn s p.1) (a : G.Out s p) (b : G.Out s q)
    (e : p.1 = q.1) : p = q := by
  obtain ⟨⟨x,i⟩,⟨y,j⟩,d,m,n,u,v⟩ := h
  rcases p with ⟨z,l⟩
  rcases q with ⟨w,k⟩
  obtain rfl : z = w := e
  obtain rfl : x = z := m
  obtain rfl : y = x := n
  exact Prod.ext rfl (Routing.collide l k i j (by rintro rfl;exact a.2 v)
    (by rintro rfl;exact b.2 u) (by rintro rfl;exact a.2 u) (by rintro rfl;exact b.2 v)
    (by rintro rfl;exact d rfl))

theorem TwiceIn.neighbors {y z : V} (m : G.Adj x y) (n : G.Adj x z) (d : y ≠ z)
    (l : y ∈ s) (k : z ∈ s) : G.TwiceIn s x := by
  obtain ⟨i,rfl⟩ := m
  obtain ⟨j,rfl⟩ := n
  exact ⟨(x,i),(x,j),fun e => d (congrArg (fun p => (G.mate p).1) e),rfl,rfl,l,k⟩

variable [Fintype V]
open Finset

theorem width_of_twice (h : ∀ x ∈ s, G.TwiceIn s x) : G.width s ≤ mass s := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ a => mem_filter.mpr ⟨mem_univ _,(mem_rim.mp a).1⟩
  exact fun _ a _ b => (h _ (mem_rim.mp a).1).same (mem_rim.mp a) (mem_rim.mp b)

theorem Linked.simple_of_large (l : G.Linked 3) (f : G.Full) (k : 2 < Fintype.card V) :
    G.Simple := by
  refine ⟨fun p _ => f p,?_⟩
  intro v i j _ _ e
  by_contra d
  let p := (v,i)
  let q := (v,j)
  let w := (G.mate q).1
  let s : Set V := {v,w}
  have ne : p ≠ q := fun h => d (congrArg Prod.snd h)
  have a : ∀ x ∈ s, G.TwiceIn s x := by
    rintro x (rfl|h)
    · exact ⟨p,q,ne,rfl,rfl,Or.inr e,Or.inr rfl⟩
    obtain rfl : x = w := h
    exact ⟨G.mate p,G.mate q,G.flip.injective.ne ne,e,rfl,
      by rw [G.flip]; exact Or.inl rfl,by rw [G.flip]; exact Or.inl rfl⟩
  have u : mass s ≤ 2 := by
    simpa only [mass.single,Set.singleton_union,s] using mass.union ({v} : Set V) {w}
  obtain ⟨z,_,r⟩ := mass.witness (t := Set.univ) (u.trans_lt (by rwa [mass.all]))
  exact (l.side (x := v) (Or.inl rfl) r).not_gt ((width_of_twice a).trans_lt (by omega))

#print axioms Linked.simple_of_large

end
end SCG.Graph
