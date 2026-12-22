import SCGSequence

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
namespace Panel
variable {T : Type} [Size n] {P : Panel n T} {a : Site n ⊕ T → V} {b : Bool} {x : T}
variable {i j l : Fin n} {z : Corner}
def dart (a : Site n ⊕ T → V) (i j : Fin n) (k : Corner) : Dart V :=
  (a (.inl ((i,j),k)),2)

def row (a : Site n ⊕ T → V) (i : Fin n) (c : List (Fin n)) : Set V :=
  {v | ∃ j ∈ c, ∃ k, a (.inl ((i,j),k)) = v}

def northSide (a : Site n ⊕ T → V) (i : Fin n) (c : List (Fin n)) :=
  c.map (fun j => dart a i j 0)

def southSide (a : Site n ⊕ T → V) (i : Fin n) (c : List (Fin n)) :=
  c.reverse.map (fun j => dart a i j 2)

theorem edge (h : View P.graph G a) {p : Dart (Site n)} (u : P.seat.Free p) :
    G.mate (liftDart (a ∘ Sum.inl) p) = liftDart (a ∘ Sum.inl) ((quad n).graph.mate p) := by
  have t : P.graph.Used (P.seat.old p) :=
    fun e => (quad n).full.used _ (P.seat.old_inj ((Seat.normal u).symm.trans e))
  exact (h.follow _ t).trans (congrArg (liftDart a) (Seat.normal u))

theorem around (h : View P.graph G a) (i j : Fin n) (z : Corner) :
    G.mate (a (.inl ((i,j),z)),0) = (a (.inl ((i,j),next z)),1) :=
  edge h (p := (((i,j),z),0)) (free <| Or.inr (Or.inr (by simp)))

theorem eastSide (h : View P.graph G a) (i j : Fin n) :
    G.mate (dart a i j 1) = dart a i (next j) 3 :=
  edge h (p := (((i,j),1),2)) (free <| Or.inr (Or.inl (by simp)))

theorem downSide (h : View P.graph G a) (i j l : Fin n) (e : i.val+1 = l.val) :
    G.mate (dart a i j 2) = dart a l j 0 := by
  have u := edge h (p := (((i,j),2),2)) (free <| Or.inr (Or.inl (by simp)))
  rw [Quad.edge2,vertical j e] at u
  exact u

theorem under (h : View P.graph G a) (j : Fin n) :
    G.mate (dart a (last n) j 2) = dart a (last n) (twin j) 2 := by
  have u := edge h (p := (((last n,j),2),2)) (free <| Or.inr (Or.inl (by simp)))
  rw [Quad.edge2,floor] at u
  exact u

variable [Fintype V]

theorem brick (h : View P.graph G a) (r : G.Full) (i j : Fin n) :
    G.Rectangle (row a i [j]) [dart a i j 0] [dart a i j 1] [dart a i j 2] [dart a i j 3] := by
  let v := fun k : Corner => a (.inl ((i,j),k))
  have inj : Function.Injective v := by
    intro k l e
    exact (Prod.mk.inj (Sum.inl.inj (h.inj e))).2
  have s : row a i [j] = {v 0} ∪ {v 1} ∪ {v 2} ∪ {v 3} := by
    ext w
    simp only [row,Set.mem_ofPred_eq,List.mem_singleton,exists_eq_left,Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨k,rfl⟩
      rcases cases4 k with rfl|rfl|rfl|rfl <;> simp [v]
    rintro (((rfl|rfl)|rfl)|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  rw [s]
  exact Rectangle.square r (v 0) (v 1) (v 2) (v 3)
    (around h i j 0) (around h i j 1) (around h i j 2) (around h i j 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))

theorem row_rect (h : View P.graph G a) (r : G.Full) (i : Fin n)
    {c : List (Fin n)} (u : Run c j l) :
    G.Rectangle (row a i c) (northSide a i c) [dart a i l 1] (southSide a i c) [dart a i j 3] := by
  induction u with
  | one j => exact brick h r i j
  | @step c j k l e u ih =>
    have dis : Disjoint (row a i [j]) (row a i c) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨y,g,z,rfl⟩ ⟨x,m,w,b⟩
      obtain rfl : y = j := List.mem_singleton.mp g
      have eq := (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (h.inj b))).1).2
      have := (u.mem _).mp m
      omega
    have eq : row a i (j::c) = row a i [j] ∪ row a i c := by
      ext v
      simp only [row,Set.mem_union,Set.mem_ofPred_eq,List.mem_cons]
      grind
    rw [eq]
    have t := (brick h r i j).across ih (by simp [backList,eastSide h,next_of_val e]) dis
    simpa [northSide,southSide] using t

#print axioms row_rect

end Panel

end Cylinder

end
end SCG.Graph
