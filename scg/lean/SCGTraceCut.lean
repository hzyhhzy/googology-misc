import SCGGuard
import SCGLoomSink

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
variable [Fintype V] [Fintype W] {s t : Set V} {u : Set W}

theorem Linked.sub_of_out (h : G.Linked 3) (n : s.Nonempty)
    (e : ∀ p, G.Out s p ↔ G.Out t p) : t ⊆ s := by
  intro x a
  by_contra b
  obtain ⟨y,hyp⟩ := n
  have w := h.side (s := t \ s) (x := x) (y := y) ⟨a,b⟩ (fun z => z.2 hyp)
  obtain ⟨p,m⟩ := card_pos.mp (show 0 < (G.rim (t \ s)).card from lt_of_lt_of_le (by decide) w)
  obtain ⟨⟨i,j⟩,k⟩ := mem_rim.mp m
  apply k
  constructor
  · exact by_contradiction fun r => j ((e p).mpr ⟨i,r⟩).1
  intro r
  exact ((e (G.mate p)).mp ⟨r,by rwa [flip_flip]⟩).2 (by rwa [flip_flip])

theorem Routing.trace_cut (g : Routing G H f) (c : G.Linked 3) (n : s.Nonempty)
    (l : ∀ p, G.Out s p → ∃ q, H.Out u q ∧ g.arc q p)
    (r : ∀ q, H.Out u q → ∃ p, G.Out s p ∧ g.arc q p) :
    f ⁻¹' u ⊆ s := by
  apply c.sub_of_out n
  intro p
  constructor
  · intro x
    obtain ⟨q,a,b⟩ := l p x
    apply g.crosses a b
    intro w m z
    obtain ⟨d,y,k⟩ := r w m
    exact x.2 ((g.unique k z) ▸ y.1)
  intro y
  obtain ⟨q,a,b⟩ := g.across_exists y
  obtain ⟨d,x,h⟩ := r q a
  exact g.unique h b ▸ x

#print axioms Routing.trace_cut

end
end SCG.Graph
