import SCGBuild
import SCGFinite

/-! Topological containment of the graphs made from two patterns yields a
map of part positions, with actual topological models on all the parts. -/
namespace SCG.Graph.Pattern
noncomputable section
open scoped Classical

variable {A V W : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X}
  {t s : Pattern A} {k : ℕ} {G : Graph V} {H : Graph W}

structure Aligned (D : Kit X) (t s : Pattern A) (p : t.Pos → s.Pos) (i : t.Pos)
    (g : X (t.label i) → X (s.label (p i))) : Prop where
  route : Nonempty (Routing (Graphs D t i) (Graphs D s (p i)) g)
  child : ∀ k j, t.Child i k j → p i ≠ p j →
    g (D.pin (t.label i) k) = dirVertex D s (p i) (s.dir (p i) (p j))
  parent : ∀ j k, t.Child j k i → p i ≠ p j →
    g (D.up (t.label i)) = dirVertex D s (p i) (s.dir (p i) (p j))

def Match (D : Kit X) (t s : Pattern A) (p : t.Pos → s.Pos) :=
  ∀ i, ∃ g, Aligned D t s p i g

theorem Match.top {p : t.Pos → s.Pos} (m : Match D t s p) (i) :
    (D.part (t.label i)).Top (D.part (s.label (p i))) := by
  obtain ⟨g,h⟩ := m i
  exact ⟨_,h.route⟩

namespace Built
variable [Fintype V] [Fintype W]

theorem aligned_at {f : V → W} {p : t.Pos → s.Pos}
    (b : Built D t G) (c : Built D s H) (a : Routing G H f)
    (l : Atlas.Placement b.chart c.chart f p) (i : t.Pos) :
    ∃ g, Aligned D t s p i g ∧ ∀ v, b.chart.Owns i v →
      g (b.chart.site i v) = c.chart.site (p i) (f v) := by
  obtain ⟨r,hr,h⟩ := l.compatible b.flexible i
  obtain ⟨u⟩ := b.flexible.lift i r hr
  let g := c.chart.site (p i) ∘ (f ∘ r)
  have main : Nonempty (Routing (Graphs D t i) (Graphs D s (p i)) g) :=
    ⟨(c.chart.part _).project (u.comp a) (D.full _) (l i r hr)⟩
  refine ⟨g,⟨main,?_,?_⟩,?_⟩
  · intro k j e ne
    exact (h _ _ _ (b.child i k j e) ne).unique (c.direction _ _ ne)
  · intro j k e ne
    exact (h _ _ _ (b.child j k i e).symm ne).unique (c.direction _ _ ne)
  · intro v own
    have z := (own.only _).mp (hr (b.chart.site i v))
    change c.chart.site (p i) (f (r _)) = _
    rw [z]

theorem placement {f : V → W} (b : Built D t G) (c : Built D s H) (a : Routing G H f) :
    ∃ p, Atlas.Placement b.chart c.chart f p ∧ Match D t s p := by
  obtain ⟨p,u⟩ := Atlas.Placement.exists_placement a b.flexible
    (fun i => D.cyclic (t.label i)) c.chart
  exact ⟨p,u,fun i => (b.aligned_at c a u i).imp fun _ e => e.1⟩

theorem matching (b : Built D t G) (c : Built D s H) (h : G.Top H) :
    ∃ p, Match D t s p := by
  obtain ⟨_,⟨a⟩⟩ := h
  obtain ⟨p,_,k⟩ := b.placement c a
  exact ⟨p,k⟩

end Built

abbrev Valid (D : Kit X) := {t : Pattern A // Good D t}

theorem realize (D : Kit X) : ∃ r : Valid D → Code, ∀ t s, subcubic (r t) (r s) →
    ∃ p, Match D t.val s.val p := by
  choose V ft G u using fun t : Valid D => Built.make t.property
  let r (t : Valid D) := @code (V t) (ft t) (G t)
  refine ⟨r,?_⟩
  intro t s h
  letI := ft t
  letI := ft s
  exact (u t).some.matching (u s).some ((code_iff _ _).mp h)

#print axioms Built.placement
#print axioms realize

end
end SCG.Graph.Pattern
