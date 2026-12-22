import SCGPortion
import SCGBag

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}

abbrev Component (G : Graph V) := {s : Set V // ∃ x, s = cluster G.Adj Set.univ x}

def component (G : Graph V) (x : V) : Component G := ⟨_,x,rfl⟩

theorem in_component (x : V) : x ∈ (G.component x).val := cluster_self (by trivial)

theorem component_of_mem {i : Component G} (e : x ∈ i.val) : G.component x = i := by
  obtain ⟨s,y,rfl⟩ := i
  exact Subtype.ext (cluster_same e)

theorem component_adj (h : G.Adj x y) : G.component x = G.component y :=
  (component_of_mem (cluster_closed x x (in_component x) y h)).symm

theorem component_joined (i : Component G) : Joined G.Adj i.val := by
  obtain ⟨s,x,rfl⟩ := i
  exact joined_cluster (by trivial)

theorem component_closed (i : Component G) : G.Closed i.val := by
  obtain ⟨s,x,rfl⟩ := i
  exact cluster_closed _

abbrev Pieces (G : Graph V) := ∀ i : Component G, Piece G i.val

namespace Pieces

variable (d : Pieces G) (e : Pieces H) (u : Component G → Component H)
  (m : ∀ i, Minor (d i).graph.Adj (e (u i)).graph.Adj)

def back (i : Component G) := (m i).comp (e (u i)).into

theorem lands (i : Component G) (z : Fin (d i).n) (h : w ∈ (back d e u m i).part z) :
    H.component w = u i := by
  obtain ⟨v,_,h⟩ := h
  obtain rfl : w = (e (u i)).back v := h
  exact component_of_mem ((e (u i)).name.symm v).property

def images (x : V) : Set W :=
  (back d e u m (G.component x)).part ((d _).name ⟨x,in_component _⟩)

theorem localize {i : Component G} (h : x ∈ i.val) :
    images d e u m x = (back d e u m i).part ((d i).name ⟨x,h⟩) := by
  obtain rfl := component_of_mem h
  rfl

def assemble (k : Function.Injective u) : Minor G.Adj H.Adj where
  part := images d e u m
  connected x := (back d e u m _).connected _
  apart := by
    intro x y w a b
    have l := (lands d e u m (G.component x) _ a).symm.trans
      (lands d e u m (G.component y) _ b)
    have h : y ∈ (G.component x).val := (k l).symm ▸ in_component y
    rw [localize d e u m h] at b
    exact congrArg Subtype.val ((d _).name.injective ((back d e u m _).apart a b))
  edge := by
    intro x y a
    have h : y ∈ (G.component x).val := (component_adj a).symm ▸ in_component y
    rw [localize d e u m h]
    exact (back d e u m (G.component x)).edge _ _ (((d _).adj _ _).mpr a)

#print axioms assemble
end Pieces

end
end SCG.Graph
