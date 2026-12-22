import SCGFold

namespace SCG.Graph
noncomputable section
open Finset SCG.Bit
open scoped Classical Fin.CommRing
variable {V : Type} {G : Graph V} {s t : Set V} {u v w : V} {p q : Dart V}
  {x y : Dart V → Bit}
variable [Fintype V] {a b c d : List (Dart V)} {A : Set V} {x' y' : Dart V → Bit}


/-- Four consecutive pieces of a clockwise boundary. The south side
and west side are read in the reverse coordinate direction. -/
def Rectangle (G : Graph V) (s : Set V) (a b c d : List (Dart V)) :=
  G.Sheet s (a ++ b ++ c ++ d)

namespace Rectangle
variable {e f g h : List (Dart V)}

theorem turn (x : G.Rectangle s a b c d) : G.Rectangle s b c d a := by
  have u : G.Sheet s (a ++ (b ++ c ++ d)) := by simpa [Rectangle] using x
  exact u.rotate

theorem stack (x : G.Rectangle s a b c d) (y : G.Rectangle t e f g h)
    (w : G.backList c = e) (z : Disjoint s t) :
    G.Rectangle (s ∪ t) a (b ++ f) g (h ++ d) := by
  have l : G.Sheet s (d ++ a ++ b ++ c) := x.turn.turn.turn
  have r : G.Sheet t (e ++ (f ++ g ++ h)) := by simpa [Rectangle] using y
  have m : G.Sheet (s ∪ t) (d ++ (a ++ b ++ f ++ g ++ h)) := by
    simpa using l.zip r w z
  simpa [Rectangle] using m.rotate

theorem across (x : G.Rectangle s a b c d) (y : G.Rectangle t e f g h)
    (w : G.backList b = h) (z : Disjoint s t) :
    G.Rectangle (s ∪ t) (a ++ e) f (g ++ c) d :=
  (x.turn.turn.turn.stack y.turn.turn.turn w z).turn

theorem closeSides (x : G.Rectangle s a b [] d) (w : G.backList b = d) : G.Sheet s a := by
  have u : G.Sheet s (a ++ (b ++ d)) := by simpa [Rectangle] using x
  exact u.rotate.strip w

theorem single (reg : G.Full) (v : V) :
    G.Rectangle {v} [(v,2)] [(v,0)] [] [(v,1)] :=
  Sheet.vertex reg v 2 0 1 (by decide) (by decide) (by decide)

theorem side {r t : V} (x : G.Rectangle s a [(r,0)] [] [(t,1)])
    (reg : G.Full) (v : V) (k : G.mate (r,0) = (v,1)) (n : v ∉ s) :
    G.Rectangle (s ∪ {v}) (a ++ [(v,2)]) [(v,0)] [] [(t,1)] :=
  x.across (single reg v) (by simp [backList,k]) (Set.disjoint_singleton_right.mpr n)

theorem square (reg : G.Full) (u v w z : V) (h1 : G.mate (u,0) = (v,1))
    (h2 : G.mate (v,0) = (w,1)) (h3 : G.mate (w,0) = (z,1))
    (h4 : G.mate (z,0) = (u,1)) (e : v ≠ u) (g : w ≠ u) (f : w ≠ v)
    (t : z ≠ u) (l : z ≠ v) (k : z ≠ w) :
    G.Sheet ({u} ∪ {v} ∪ {w} ∪ {z}) [(u,2),(v,2),(w,2),(z,2)] := by
  have p := (single reg u).side reg v h1 e
  have q := p.side reg w h2 (by simp [g,f])
  exact (q.side reg z h3 (by simp [t,l,k])).closeSides (by simp [backList,h4])

#print axioms square
#print axioms stack
end Rectangle

end
end SCG.Graph
