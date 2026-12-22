import SCGContraction

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
namespace CornerGraph

def rot (i : Slot) : Slot := if i = 0 then 1 else if i = 1 then 2 else 0
def inv (i : Slot) : Slot := if i = 0 then 2 else if i = 1 then 0 else 1

theorem r_i : ∀ i, rot (inv i) = i := by decide
theorem i_r : ∀ i, inv (rot i) = i := by decide
theorem meet : ∀ i j, i = j ∨ rot i = j ∨ inv i = j := by decide

def turn (G : Graph V) (v : Dart (Dart V)) : Dart (Dart V) :=
  if v.2 = 0 then ((v.1.1,rot v.1.2),1)
  else if v.2 = 1 then ((v.1.1,inv v.1.2),0) else (G.mate v.1,2)

def graph (G : Graph V) : Graph (Dart V) where
  mate := turn G
  flip := by
    rintro ⟨⟨v,i⟩,j⟩
    rcases slots j with rfl|rfl|rfl <;> simp [turn,r_i,i_r]

def expansion (G : Graph V) : Torso.Expansion (graph G) G Prod.fst where
  put p := (p,2)
  inj := fun _ _ e => congrArg Prod.fst e
  start _ := rfl
  flip _ := rfl
  cover := by
    rintro ⟨⟨v,i⟩,j⟩ k
    rcases slots j with rfl|rfl|rfl
    · exact (k rfl).elim
    · exact (k rfl).elim
    exact ⟨_,rfl⟩

theorem across (G : Graph V) (p : Dart V) : (graph G).Adj p (G.mate p) := ⟨2,rfl⟩

theorem triangle (G : Graph V) (h : p.1 = q.1) : Close (graph G).Adj p q := by
  rcases p with ⟨v,i⟩
  rcases q with ⟨w,j⟩
  obtain rfl : v = w := h
  rcases meet i j with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨0,rfl⟩
  exact Or.inr ⟨1,rfl⟩

end CornerGraph

abbrev PhysicalWire (G : Graph V) := ↥(G.circuit Set.univ).wire

def knotted (G : Graph V) (e d : G.PhysicalWire) :=
  ∃ v, G.Incident v e.val ∧ G.Incident v d.val

theorem line_member (h : e ∈ (G.circuit Set.univ).wire) (a : p ∈ e) : G.line p = e := by
  obtain ⟨_,_,q,_,_,rfl⟩ := h
  rcases (show p = q ∨ p = G.mate q from a) with rfl|rfl
  · rfl
  exact line_flip _ _

def edge_minor (G : Graph V) : Minor G.knotted (CornerGraph.graph G).Adj where
  part := Subtype.val
  connected := by
    rintro ⟨_,_,_,p,_,_,rfl⟩
    exact Joined.pair (fun _ _ => Adj.symm) (CornerGraph.across G p)
  apart := by
    intro e d _ h k
    exact Subtype.ext ((line_member e.property h).symm.trans (line_member d.property k))
  edge := by
    rintro e d ⟨v,⟨p,m,_,u⟩,⟨q,n,_,k⟩⟩
    exact ⟨p,by rw [← u]; simp [line],q,by rw [← k]; simp [line],
      CornerGraph.triangle G (m.trans n.symm)⟩

#print axioms edge_minor

end
end SCG.Graph
