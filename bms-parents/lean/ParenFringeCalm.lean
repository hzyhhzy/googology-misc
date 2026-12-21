import ParenRootPath
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Fringe
variable (w : Fringe P Q a b p q)
include w

theorem calm (ia : i≤a) (z : StableRoot P Q a b p q i)
    (hu : 0<u) (n : q+u≤Q.n) (t : Calm P i (p+u)) : Calm Q i (q+u) := by
  have ap := w.ap
  have len := w.size
  have f : Port a b p q i i := .fixed ia
  constructor
  · intro y l g h m
    have c := w.edge hu n (by omega : 0<1)
    have ip := (w.comp f c).mpr l
    by_cases hi : q<y
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
      have d := w.edge (by omega) (by omega : q+v≤Q.n) (by omega : 0<1)
      exact (w.comp c d).mp (t.first ip ((w.lt c (w.atPos (by omega : 0<v))).mpr g)
        (by omega) ((w.comp f d).mpr m))
    by_cases low : y≤a
    · have d := w.past low 1
      have e := t.first ip ((w.lt c (.fixed low)).mpr g) (by omega) (by omega)
      rw [←d];exact (w.comp c (.fixed (Nat.le_trans (P.le _ _) low))).mp e
    by_cases eq : y=a+1
    · subst y
      obtain ⟨bp,e⟩ := z.first (by omega) m
      have d := t.first ip ((w.lt c (.anchor bp (by omega))).mpr g) (by omega) (by omega)
      rw [e] at d
      exact (w.comp c (.fixed (Nat.le_of_lt_succ (Q.lt (by omega : 0<a+1) 1)))).mp d
    have d := z.rest (by omega) (by omega) m
    rcases c with v|v|⟨_,v⟩ <;> omega
  intro y r hr l g h m
  have c := w.edge hu n (by omega : 0<r)
  have ip := (w.comp f c).mpr l
  by_cases hi : q<y
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
    have d := w.edge (by omega) (by omega : q+v≤Q.n) (by omega : 0<r)
    have path := w.toParallel.flip.path (w.atPos hu) (w.atPos (by omega : 0<v))
      (by omega) (by omega) (by omega : 0<r-1) m
    exact (w.comp c d).mp (t.high hr ip ((w.lt c (w.atPos (by omega : 0<v))).mpr g) (by omega) path)
  have reach := (w.mq.mono n (.one Q r (q+u)) (Nat.sub_le r 1)).squeeze m (Nat.le_of_lt g)
  rcases w.rootPath z hu n (by omega) (by omega) m reach l g with ⟨ya,path⟩|⟨eq,bp,path,le⟩
  · rw [←w.past ya]
    exact (w.comp c (.fixed (Nat.le_trans (P.le _ _) ya))).mp
      (t.high hr ip ((w.lt c (.fixed ya)).mpr g) (by omega) path)
  subst y
  rw [Nat.sub_add_cancel (by omega : 0<r)] at le
  have e := t.high hr ip ((w.lt c (.anchor bp (by omega))).mpr g) (by omega) path
  exact (w.comp c (.fixed (Nat.le_of_lt_succ (Q.lt (by omega : 0<a+1) r)))).mp (Nat.le_trans e le)

end Fringe

end BM.Table
