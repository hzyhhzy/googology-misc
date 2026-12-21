import ParenParallel
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {L M : Nat → Nat → Prop}

namespace Parallel
variable (w : Parallel P Q p q L)
include w

theorem lead (hu : 0<u) (lt : u<v) (hv : q+v≤Q.n)
    (o : Lead P r (p+u) (p+v)) : Lead Q r (q+u) (q+v) := by
  intro j hj pre
  apply (w.comp (w.edge (by omega) hv (by omega)) (w.edge hu (by omega) (by omega))).mp
  apply o _ hj
  intro k hk hk'
  exact (w.eq (w.edge (by omega) hv (by omega)) (w.edge hu (by omega) (by omega))).mpr (pre _ hk hk')

theorem shifted (hu : 0<u) (lt : u<v) (hv : q+v+t≤Q.n) (hr : 0<r) :
    L (move (p+u) (p+v-(p+u)) (P.p (p+u+t) r))
      (move (q+u) (q+v-(q+u)) (Q.p (q+u+t) r)) :=
  w.moveEdge (w.addEdge hu (by omega) hr) hu _

theorem rival (hu : 0<u) (lt : u<v) (o : Rival P (p+u) (p+v)) :
    Rival Q (q+u) (q+v) := by
  intro t ht hv st mt r hr pre
  have h : 0<v := by omega
  apply (w.comp (w.addEdge h hv hr) (w.shifted hu lt hv hr)).mp
  apply o t ht (by have := w.size;omega) _ _ r hr
  · intro j hj hj'
    exact (w.eq (w.addEdge h hv hj) (w.shifted hu lt hv hj)).mpr (pre _ hj hj')
  · intro k hk ht
    exact (w.comp (w.atPos h) (w.addEdge h (by omega : q+v+k≤Q.n) (Nat.succ_pos 0))).mpr (st _ hk ht)
  intro k hk hk' j hj
  have n : q+v+k≤Q.n := by omega
  exact (w.eq (w.addEdge h n hj) (w.shifted hu lt n hj)).mpr (mt _ hk hk' _ hj)

theorem pair (hu : 0<u) (z : Pair Q r (q+u) (q+v)) : Pair P r (p+u) (p+v) := by
  have lt := z.lt
  have hv := z.le
  have hi : 0<v := by omega
  refine ⟨z.row,by omega,by omega,by have := w.size;omega,?_,?_⟩
  · by_cases e : r=0
    · rw [e];exact .base _ (by omega)
    exact w.flip.path (w.atPos hi) (w.atPos hu) (by omega) (by have := w.size;omega) (by omega) z.path
  exact (w.eq (w.edge hu (by omega) (by omega)) (w.edge hi hv (by omega))).mpr z.eq

theorem ordered (hi : 0<i) (ord : Ordered P (p+i)) : Ordered Q (q+i) := by
  intro r x y hx z
  have hy := z.lt
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show q≤x by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show q≤y by omega)
  have hv := z.le
  have o := ord (by omega) (w.pair (by omega) z)
  refine ⟨w.lead (by omega) (by omega) hv o.lead,?_⟩
  intro tie
  apply w.rival (by omega) (by omega)
  apply o.next
  intro k hk
  exact (w.eq (w.edge (by omega) hv (by omega)) (w.edge (by omega) (by omega) (by omega))).mpr (tie _ hk)

end Parallel

end BM.Table
