import SCGRoundArc
import SCGGrid

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
theorem four_blocks {A B C D : Set V}
    (a : Joined G.Adj A) (b : Joined G.Adj B) (c : Joined G.Adj C) (d : Joined G.Adj D)
    (ab : Disjoint A B ∧ Touches G.Adj A B) (ac : Disjoint A C ∧ Touches G.Adj A C)
    (ad : Disjoint A D ∧ Touches G.Adj A D) (bc : Disjoint B C ∧ Touches G.Adj B C)
    (bd : Disjoint B D ∧ Touches G.Adj B D) (cd : Disjoint C D ∧ Touches G.Adj C D) :
    Nonempty (Minor (Clique (Fin 4)) G.Adj) := by
  let f : Fin 4 → Set V
    | 0 => A
    | 1 => B
    | 2 => C
    | 3 => D
  have enum : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have e {i j} (h : i < j) : Disjoint (f i) (f j) ∧ Touches G.Adj (f i) (f j) := by
    rcases enum i with rfl|rfl|rfl|rfl <;> rcases enum j with rfl|rfl|rfl|rfl <;>
      first | exact ab | exact ac | exact ad | exact bc | exact bd | exact cd | omega
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i
    rcases enum i with rfl|rfl|rfl|rfl <;> first | exact a | exact b | exact c | exact d
  · intro i j v x y
    rcases lt_trichotomy i j with l|l|l
    · exact (Set.disjoint_left.mp (e l).1 x y).elim
    · exact l
    exact (Set.disjoint_left.mp (e l).1 y x).elim
  intro i j l
  rcases lt_or_gt_of_ne l with g|g
  · exact (e g).2
  exact (e g).2.symm (fun _ _ => Adj.symm)

variable {l : ℕ → V} {m n i j k : ℕ}

namespace Round

def Spoke (G : Graph V) (l : ℕ → V) (m n : ℕ) (s : Set V) (i : ℕ) :=
  m ≤ i ∧ i ≤ n ∧ ∃ x ∈ s, G.Adj x (l i)

theorem wheel (h : G.Round l m n) (t : Joined G.Adj s)
    (p : Disjoint s (arcSet l m n)) (a : Spoke G l m n s i) (b : Spoke G l m n s j)
    (c : Spoke G l m n s k) (u : i < j) (v : j < k) :
    Nonempty (Minor (Clique (Fin 4)) G.Adj) := by
  obtain ⟨am,_,x,d,e⟩ := a
  obtain ⟨_,_,y,f,g⟩ := b
  obtain ⟨_,kn,z,r,w⟩ := c
  apply four_blocks t (h.joined am (by omega)) (h.joined (i := i+1) (j := j) u (by omega))
    (h.joined (i := j+1) (j := n) (by omega) le_rfl)
  · exact ⟨p.mono_right (arc_sub _ le_rfl (by omega)),x,d,_,on_arc _ am le_rfl,Or.inr e⟩
  · exact ⟨p.mono_right (arc_sub _ (by omega) (by omega)),y,f,_,on_arc _ u le_rfl,Or.inr g⟩
  · exact ⟨p.mono_right (arc_sub _ (by omega) le_rfl),z,r,_,on_arc _ v kn,Or.inr w⟩
  · exact ⟨h.separate (by omega) (by omega),h.consecutive am u (by omega)⟩
  · exact ⟨h.separate (by omega) le_rfl,_,on_arc _ le_rfl am,_,on_arc _ (by omega) le_rfl,
      Or.inr h.back.symm⟩
  exact ⟨h.separate (by omega) le_rfl,h.consecutive u (by omega) le_rfl⟩

#print axioms wheel
end Round

end
end SCG.Graph
