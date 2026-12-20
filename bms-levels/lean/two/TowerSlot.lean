import TowerTail
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

variable {w : List Nat}

/-- Both sides graft the same active tree and then close the same outer roots. -/
theorem common (ha : a ≤ D.n) (p : Tree P) :
    Slot (glue (glue D leaf a) Q (D.n+1)) (glue (glue D P a) Q (D.n+1))
        (D.n+1) 1 (D.n+1) (D.n+P.n) := by
  let E := glue D leaf a
  let F := glue D P a
  have e : E.n=D.n+1 := rfl
  have h : F.n=D.n+P.n := rfl
  have f := p.pos
  have pr := slot_pre D ha f
  refine ⟨Nat.le_refl _, by omega, by simp,by simp,by simp,?_,?_⟩
  · intro x r hx
    have := hx.le
    rw [←(before E Q (D.n+1)).eq (by omega : x ≤ E.n),
        ←(before F Q (D.n+1)).eq (by omega : x ≤ F.n)]
    exact pr.eq (by change x ≤ D.n+1;omega) r
  intro i hi hi' r hr
  simp only [glue_n] at hi'
  have le : i ≤ Q.n := by omega
  change Link _ _ _ _ _ ((glue E Q (D.n+1)).p (E.n+i) r)
    ((glue F Q (D.n+1)).p (F.n+i) r)
  by_cases one : i=1
  · subst i
    rw [start (by omega : D.n+1 ≤ E.n) le hr, start (by omega : D.n+1 ≤ F.n) le hr]
    apply Link.fixed
    split
    · exact .of_le (by omega) (by omega)
    exact .zero _ _ _
  rw [part E Q _ (by omega : 1<i) le,part F Q _ (by omega : 1<i) le]
  by_cases z : Q.p i r = 0
  · rw [z,move_zero,move_zero];exact .fixed (.zero _ _ _)
  have l : 1 ≤ Q.p i r := by omega
  rw [move_ge l,move_ge l,Nat.add_comm (Q.p i r) E.n,Nat.add_comm (Q.p i r) F.n]
  exact .inner l

theorem image (ha : a ≤ D.n) (p : Tree P) :
    Image (glue D P a) (glue (glue D leaf a) P (D.n+1))
      (D.n+1) 1 (move (D.n+1) 1) := by
  let E := glue D leaf a
  have en : E.n=D.n+1 := rfl
  let X := glue E P (D.n+1)
  have ep : Pre E X := before _ _ _
  have pos := p.pos
  have ht : D.n+1 ≤ (glue D P a).n := by rw [glue_n];omega
  refine ⟨by omega,ht,?_,fun _ _ l _ => move_mono l,
          fun _ h => move_lt h _,?_,?_⟩
  · rw [move_ge ht,glue_n,glue_n,glue_n,leaf_n];omega
  · intro r hr
    rw [show r=0 by omega];exact Chain.base _ (move_low _ _ _)
  intro i r hi hr
  left
  rw [glue_n] at hi
  by_cases u : i ≤ D.n
  · have le := D.le i r
    rw [←(before D P a).eq u,move_lt (by omega : i<D.n+1),
        move_lt (by omega : D.p i r<D.n+1),((before D leaf a).trans ep).eq u]
    exact .one _ _ _
  by_cases j : i=D.n+1
  · subst i
    rw [start ha pos hr,move_self]
    by_cases f : r=1
    · rw [f,if_pos rfl,move_lt (by omega : a < D.n+1)]
      exact (edge (D := E) (a := D.n+1) (by omega) p).trans
        ((edge ha leaf_tree).pre ep (by simp))
    rw [if_neg f,move_lt (by omega : 0<D.n+1)]
    exact .zero _ _ _
  let j := i-D.n
  have hj : 1<j := by unfold j;omega
  have hj' : j ≤ P.n := by unfold j;omega
  rw [move_ge (by omega : D.n+1 ≤ i),show i+1=E.n+j by unfold j;omega,
      show i=D.n+j by unfold j;omega,part D P a hj hj']
  have m : move (D.n+1) 1 (move 1 D.n (P.p j r)) = move 1 E.n (P.p j r) := by
    unfold move
    repeat' first | split | omega
  rw [m,←part E P (D.n+1) hj hj']
  exact .one _ _ _

end BM.Table.Tower
