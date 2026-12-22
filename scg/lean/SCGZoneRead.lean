import SCGRelayTrack

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
namespace Zone
open Graph.Cylinder
variable {z v : Zone n} {s : z.Point} {b : Bool}
variable {f : z.Pt → v.Pt} {t : v.Point}

theorem Arms.address (g : z.Arms v f) : z.D.Rules v.D f := by
  intro i j _ x y e
  by_cases m : x ∈ (z.D.stamp i).noneAt
  · exact Or.inl m
  right
  by_cases p : y ∈ (v.D.stamp j).carry
  · exact Or.inl p
  have u := g (z.D.cell i x) m
  rw [e,plug_plain p] at u
  obtain ⟨r,d,l,k⟩ := Zone.address (z.allows _) u
  exact Or.inr ((pure d).symm ▸ And.intro l k)

theorem Arms.cell (g : z.Arms v f) (h : z.D.Pinned v.D f s t) (b : Bool) :
    Tracks (z.plug (Tower.cell pad s b)) (v.plug (Tower.cell pad t b)) := by
  have u : f (Tower.cell pad s b) = Tower.cell pad t b := h.payload b
  exact u ▸ g (Tower.cell pad s b) (safe s (.inr b))

theorem Arms.read (g : z.Arms v f) (r : Nonempty (Routing z.D.graph v.D.graph f)) :
    Tower.Reads (n := pad) (s := z.init) (c := v.init) f := by
  refine ⟨r,g.address,?_,?_,?_⟩
  · intro i m x _
    have h := g (marker pad i x) (safe i (.inl x))
    rw [plug_mark i x m] at h
    exact upper_bound (v.allows _) h
  · intro i j p m u
    have y := g.cell p false
    have a := g.cell p true
    rw [plug_actual i m,plug_actual j u] at y
    rw [plug_peak i m,plug_peak j u] at a
    exact ⟨y.tone,a.height⟩
  intro i j p m u b k
  have h := g.cell p b
  rw [plug_low i m b (small i b k)] at h
  by_cases o : AtMost d1 (j.1.x.arm b)
  · rw [plug_low j u b o] at h
    exact h.call
  rw [plug_high j u b o] at h
  obtain ⟨_,l,q⟩ := h
  rw [l.dummy] at q
  cases q

theorem le (g : Leads (.atom z) (.atom v)) : z.x.val ≤ v.x.val := by
  obtain ⟨_,r,u⟩ := arms g
  exact (u.read r).le (q := n+3) rfl z.two rfl v.two

#print axioms Arms.read
#print axioms le
end Zone

end
end SCG.Relay
