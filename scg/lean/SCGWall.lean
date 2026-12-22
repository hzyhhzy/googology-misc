import SCGBrick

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
def wall (a : Site n ⊕ T → V) (c : List (Fin n)) : Set V :=
  {v | ∃ i ∈ c, v ∈ row a i (line n)}

def rightSide (a : Site n ⊕ T → V) (c : List (Fin n)) :=
  c.map (fun i => dart a i (last n) 1)

def leftSide (a : Site n ⊕ T → V) (c : List (Fin n)) :=
  c.reverse.map (fun i => dart a i (first n) 3)

variable {i j : Fin n} {c : List (Fin n)}

theorem down_back (h : View P.graph G a) (k : i.val + 1 = j.val) :
    G.backList (southSide a i (line n)) = northSide a j (line n) := by
  unfold northSide southSide backList
  rw [← List.map_reverse,List.reverse_reverse,List.map_map]
  exact List.map_congr_left (fun t _ => downSide h i t j k)

theorem right_back (h : View P.graph G a) (c : List (Fin n)) :
    G.backList (rightSide a c) = leftSide a c := by
  have e : next (last n) = first n := by
    have := low n
    apply Fin.ext
    have u : ¬ n-1+1 < n := by omega
    simp [next,u]
  unfold rightSide leftSide backList
  rw [← List.map_reverse,List.map_map]
  exact List.map_congr_left (fun t _ => (eastSide h t (last n)).trans (by rw [e]))

variable [Fintype V]

theorem wall_rect (h : View P.graph G a) (r : G.Full) (u : Run c i j) :
    G.Rectangle (wall a c) (northSide a i (line n)) (rightSide a c)
      (southSide a j (line n)) (leftSide a c) := by
  induction u with
  | one i =>
    have e : wall a [i] = row a i (line n) := by ext; simp [wall]
    rw [e]
    exact row_rect h r i (run n)
  | @step l i k j e u ih =>
    have dis : Disjoint (row a i (line n)) (wall a l) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨v,_,z,rfl⟩ ⟨y,m,x,_,w,b⟩
      have eq := (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (h.inj b))).1).1
      have := (u.mem _).mp m
      omega
    have eq : wall a (i::l) = row a i (line n) ∪ wall a l := by
      ext v
      simp only [wall,Set.mem_union,Set.mem_ofPred_eq,List.mem_cons]
      grind
    rw [eq]
    have t := (row_rect h r i (run n)).stack ih (down_back h e) dis
    simpa [rightSide,leftSide] using t

theorem close_bottom (h : View P.graph G a) (u : Pairs c)
    {s : Set V} {l : List (Dart V)} (d : G.Sheet s (southSide a (last n) c ++ l)) :
    G.Sheet s l := by
  induction u generalizing l with
  | nil => exact d
  | @add i j c m e _ ih =>
    let F := fun i => dart a (last n) i 2
    have v : G.mate (F j) = F i := by
      rw [← Pairs.twin_eq e m]
      exact (under h _).trans (by rw [twin_twin])
    have k : G.Sheet s (southSide a (last n) c ++ F j :: F i :: l) := by
      simpa [southSide,F] using d
    exact (ih k).fold_one v

theorem closed (h : View P.graph G a) (r : G.Full) :
    G.Sheet (Set.range (a ∘ Sum.inl)) (northSide a (first n) (line n)) := by
  have e : wall a (line n) = Set.range (a ∘ Sum.inl) := by
    ext v
    constructor
    · rintro ⟨i,_,j,_,z,rfl⟩; exact ⟨((i,j),z),rfl⟩
    rintro ⟨⟨⟨i,j⟩,z⟩,rfl⟩
    exact ⟨i,mem_line _,j,mem_line _,z,rfl⟩
  have w := (wall_rect h r (run n)).turn.turn
  let L := leftSide a (line n)
  let R := rightSide a (line n)
  let N := northSide a (first n) (line n)
  have v : G.Sheet (wall a (line n)) (southSide a (last n) (line n) ++ (L ++ N ++ R)) := by
    simpa [Rectangle,L,N,R] using w
  have k := close_bottom h (line_pairs n) v
  have u := k.rotate
  rw [e] at u
  have z : G.Sheet (Set.range (a ∘ Sum.inl)) (R ++ L ++ N) := by simpa using u
  exact z.strip (right_back h _)

#print axioms closed

end Panel

end Cylinder

end
end SCG.Graph
