import ParenPoolJoin
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

namespace PoolJoin
variable (w : PoolJoin P Q U a p x f)
include w

theorem auxiliary (hu : 0<u) (n : a+u≤U.n) (z : Auxiliary P (p+u)) :
    Auxiliary Q (a+u) := by
  have := w.size;have := w.left.le
  have e : 1<u := Nat.lt_of_le_of_ne hu fun e => w.used (by rw [e];exact z)
  have s : Auxiliary (P.take x) (p+u) := by
    refine ⟨by rw [control_eq (P.take_p (by omega : p+u≤x))];exact z.short,?_⟩
    intro i r hi l hr
    rw [take_n] at l
    rw [P.take_p (by omega : i≤x)]
    exact z.unused hi (by omega) hr
  have v := w.part.hinge.parallel.auxiliary hu n s
  refine ⟨by rw [←control_eq (w.pre.eq n)];exact v.short,?_⟩
  intro i r hi l hr hit
  by_cases b : i≤U.n
  · rw [←w.pre.eq b] at hit;exact v.unused hi b hr hit
  have := w.right.limit w.mq (by omega : U.n<i) l hr (by omega)
  omega

theorem places : PrefixPlaces x U.n (joinColors p a id id) := by
  have := w.size;have := w.ap
  constructor
  · intro i hi l
    simp only [joinColors,id];split <;> omega
  intro i j hi l n
  simp only [joinColors,id];split <;> split <;> omega

theorem layout (old : MarkedState P f c' N) (front : Layout Q a f c') :
    Layout Q U.n (joinEnds p a f f) (joinColors p a c' c') := by
  have := w.size;have := w.ap;have := w.left.le
  refine ⟨?_,?_,?_⟩
  · intro i hi n
    by_cases ia : i≤a
    · exact (front.house hi ia).map (front.closed hi ia) (fun _ _ e => if_pos e)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤i)
    exact w.house old.tended (by omega) n
  · intro i hi n
    rw [joinEnds];split
    · have := front.closed hi (by assumption);have := w.right.base;omega
    have := w.outer old.tended (by omega : 0<p+(i-a)) (by omega)
    omega
  intro i j hi l n h e
  by_cases ja : j≤a
  · rw [joinEnds,if_pos (by omega : i≤a)] at h
    rw [joinColors,if_pos (by omega : i≤a),joinColors,if_pos ja] at e
    exact front.aux hi l ja h e
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤j)
  apply w.auxiliary (by omega) n
  rw [joinColors.after (by omega : 0<v)] at e
  by_cases ia : i≤a
  · rw [joinColors,if_pos ia] at e
    exact old.palette.aux hi (by omega) (by omega) (by have := front.closed hi ia;omega) e
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤i)
  rw [joinEnds.after (by omega : 0<u)] at h
  rw [joinColors.after (by omega : 0<u)] at e
  exact old.palette.aux (by omega) (by omega) (by omega) (by omega) e

end PoolJoin

end BM.Table
