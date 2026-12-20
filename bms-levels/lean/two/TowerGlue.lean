import TowerTree
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

def nilT : Table 2 := diag 2 0
def leaf : Table 2 := diag 2 1
def pair : Table 2 := diag 2 2

@[simp] theorem nil_n : nilT.n = 0 := rfl
@[simp] theorem leaf_n : leaf.n = 1 := rfl
@[simp] theorem pair_n : pair.n = 2 := rfl

theorem leaf_tree : Tree leaf :=
  ⟨diag_ordinary _ _,Nat.one_pos,fun _ h g => by rw [leaf_n] at g;omega⟩

theorem pair_tree : Tree pair := by
  refine ⟨diag_ordinary _ _, by decide,?_⟩
  intro i hi hi'
  rw [pair_n] at hi'
  unfold pair
  rw [diag_p hi' (by omega)]
  omega

theorem lone (P : Table 2) (r : Nat) : P.p 1 r=0 := by
  have := P.lt Nat.one_pos r; omega

theorem nil_glue (P : Table 2) : glue nilT P 0 = P := by
  refine Table.ext (by simp) ?_
  intro i hi hi' r hr _
  rw [glue_n,nil_n,Nat.zero_add] at hi'
  by_cases f : i=1
  · rw [f,lone,lone]
  have e := part nilT P 0 (by omega : 1<i) hi' r
  rw [nil_n,Nat.zero_add] at e
  rw [e];unfold move;split <;> omega

theorem pre (D : Table 2) (ha : a ≤ D.n) (w : Pre P Q) :
    Pre (glue D P a) (glue D Q a) := by
  have hp := w.le
  refine ⟨by simp;omega,?_⟩
  intro i hi r
  rw [glue_n] at hi
  by_cases g : i ≤ D.n
  · rw [←(before D P a).eq g,←(before D Q a).eq g]
  by_cases f : i=D.n+1
  · by_cases e : r=0
    · rw [e,base,base]
    rw [f,start ha (by omega : 0<P.n) (by omega : 0<r),
        start ha (by omega : 0<Q.n) (by omega : 0<r)]
  let j := i-D.n
  have l : 1<j := by unfold j;omega
  have b : j ≤ P.n := by unfold j;omega
  rw [show i=D.n+j by unfold j;omega,part D P a l b,part D Q a l (by omega),w.eq b]

theorem first_pre (P : Table 2) (h : 0<P.n) : Pre leaf P := by
  refine ⟨h,?_⟩
  intro i hi r
  rw [leaf_n] at hi
  rcases Nat.eq_zero_or_pos i with g|g
  · rw [g,zero,zero]
  rw [show i=1 by omega,lone,lone]

theorem slot_pre (D : Table 2) (ha : a ≤ D.n) (h : 0<P.n) :
    Pre (glue D leaf a) (glue D P a) := pre D ha (first_pre P h)

theorem move_zero (d : Nat) : move 1 d 0=0 := move_lt Nat.one_pos _

theorem stack (d n x : Nat) : move 1 d (move 1 n x)=move 1 (d+n) x := by
  unfold move
  repeat' first | split | omega

theorem assoc (D : Table 2) (ha : a ≤ D.n) (hb : b ≤ P.n) (pb : 0 < b) :
    glue D (glue P Q b) a = glue (glue D P a) Q (D.n+b) := by
  refine Table.ext (by simp [Nat.add_assoc]) ?_
  intro i hi hi' r hr _
  by_cases u : i ≤ (glue D P a).n
  · have v := (pre D ha (before P Q b)).eq u r
    rw [←v,←(before (glue D P a) Q (D.n+b)).eq u]
  simp only [glue_n] at hi' u
  let t := i-(D.n+P.n)
  have ht : 0 < t := by unfold t;omega
  have le : t ≤ Q.n := by unfold t;omega
  have y : 1<P.n+t := by omega
  rw [show i=D.n+(P.n+t) by unfold t;omega,part D _ a y (by simp;omega)]
  rw [←Nat.add_assoc D.n P.n t]
  change _ = (glue (glue D P a) Q _).p ((glue D P a).n + t) r
  by_cases v : t=1
  · rw [v,start hb (by omega : 0<Q.n) hr,start (by simp;omega : D.n+b ≤ (glue D P a).n)
      (by omega : 0<Q.n) hr]
    split
    · rw [move_ge pb,Nat.add_comm]
    rw [move_zero]
  rw [part P Q b (by omega : 1<t) le,part (glue D P a) Q (D.n+b) (by omega : 1<t) le,
      stack,glue_n]

end BM.Table.Tower
