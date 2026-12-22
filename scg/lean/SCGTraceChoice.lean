import SCGTrace

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable [Fintype V]

namespace Trace
variable {a : G.Trace s} {c : G.Trace t}

/-- Use a specified numbering at the current width. Lower-width records
survive unchanged. -/
def replace (c : G.Trace t) (n : G.Number t) : G.Trace t where
  num := n
  prev k := if k = G.width t then some ⟨t,n⟩ else c.prev k
  here := if_pos rfl
  valid := by
    intro k m e
    split at e
    next h =>
      subst k
      cases e
      exact self_stored _ (c.valid c.here).2.2.1
    next => exact c.valid e

theorem keeps.replaced (h : a.keeps c) (w : G.width t = G.width s)
    {n : G.Number t} (e : n.Fits a.num) : a.keeps (c.replace n) := by
  intro k k' m d
  by_cases eq : k = G.width t
  · subst k
    rw [w,a.here] at d
    cases d
    exact ((c.replace n).atNum _).mpr e
  obtain ⟨l,g,r⟩ := h k k' m d
  exact ⟨_,(if_neg eq).trans g,r⟩

theorem keeps.at_equal (h : a.keeps c) (w : G.width t = G.width s) : c.num.Fits a.num := by
  have v := h _ w.ge _ a.here
  rw [← w] at v
  exact (c.atNum _).mp v

#print axioms keeps.replaced
end Trace

end
end SCG.Graph
