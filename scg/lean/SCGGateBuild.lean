import SCGGate

/-! Marked components carry a distinguished edge, far enough from the
vertices used for three-edge sums that its neighbours are preserved. -/
namespace SCG.Graph.Pattern
noncomputable section
open scoped Classical
variable {A V W : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X}
  {t s : Pattern A} {G : Graph V} {H : Graph W} {f : V → W} {tag : A → Prop}

structure Marked (D : Kit X) (tag : A → Prop) where
  edge : ∀ a, tag a → Gate (D.part a)
  pin : ∀ a (u : tag a) b, Reserved D a ((edge a u).pin b)
  close : ∀ a (u : tag a) b x, (D.part a).Adj ((edge a u).pin b) x → Reserved D a x
  rigid : ∀ a b (u : tag a) (v : tag b) (g : X a → X b),
    Routing (D.part a) (D.part b) g → Gate.Rigid (edge a u) (edge b v) g

namespace Built
variable [Fintype V] [Fintype W] (b : Built D t G) (c : Built D s H) (r : Marked D tag)

def pick (i : t.Pos) (x : X (t.label i)) := (b.onto i x).choose

@[simp] theorem picked (i : t.Pos) (x : X (t.label i)) :
    b.chart.site i (b.pick i x) = x := (b.onto i x).choose_spec

theorem at_pick (i : t.Pos) {x : X (t.label i)} (h : Reserved D (t.label i) x) :
    b.chart.Owns i (b.pick i x) := by
  unfold Atlas.Owns
  rw [picked]
  exact b.kept _ _ h

theorem kept_adj (i : t.Pos) {x y : X (t.label i)} (h : Reserved D (t.label i) x)
    (k : Reserved D (t.label i) y) (a : (D.part (t.label i)).Adj x y) :
    G.Adj (b.pick i x) (b.pick i y) := by
  obtain ⟨u⟩ := (b.chart.part i).arms b.linked (g := b.pick i) (b.picked i) (fun z => by
    obtain ⟨w,p,_⟩ := b.chart.third i z z
    exact ⟨w,p⟩)
  exact (b.chart.part i).restore u.onto (b.kept _ _ h) (b.kept _ _ k)
    (b.picked _ _) (b.picked _ _) a

def edge (i : t.Pos) (u : tag (t.label i)) : Gate G where
  pin a := b.pick i ((r.edge _ u).pin a)
  line := b.kept_adj i (r.pin _ u _) (r.pin _ u _) (r.edge _ u).line

theorem own_pin (i : t.Pos) (u : tag (t.label i)) (a : Bool) :
    b.chart.Owns i ((b.edge r i u).pin a) := b.at_pick i (r.pin _ u _)

theorem move_edge {p : t.Pos → s.Pos} (a : Routing G H f)
    (h : Atlas.Placement b.chart c.chart f p) (i : t.Pos)
    (u : tag (t.label i)) (v : tag (s.label (p i))) :
    Gate.Held (b.edge r i u) (c.edge r (p i) v) f := by
  obtain ⟨g,k,eq⟩ := b.aligned_at c a h i
  have w := r.rigid _ _ u v g k.route.some
  have track {x : X (t.label i)} (hx : Reserved D (t.label i) x)
      {z : W} (hz : c.chart.Owns (p i) z) (m : g x = c.chart.site (p i) z) :
      f (b.pick i x) = z := by
    apply (hz.only _).mp
    rw [← eq _ (b.at_pick i hx),picked,m]
  constructor
  · intro l
    obtain ⟨j,e⟩ := w.ends l
    exact ⟨j,track (r.pin _ u _) (c.own_pin r _ _ _)
      (e.trans (c.picked _ _).symm)⟩
  · intro l z t
    obtain ⟨j,e⟩ := w.ends l
    have d := (c.chart.part (p i)).adjacent c.full (c.own_pin r _ _ _) t
    change (D.part _).Adj (c.chart.site _ (c.pick _ ((r.edge _ v).pin l))) _ at d
    rw [picked] at d
    have zc : c.chart.Owns (p i) z := c.kept _ _ (r.close _ v l _ d)
    rw [← e] at d
    obtain ⟨x,p,m⟩ := w.lift j _ d
    exact ⟨_,track (r.close _ u _ x p) zc m⟩

#print axioms move_edge

end Built
end
end SCG.Graph.Pattern
