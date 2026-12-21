import ParenQuietPrefix
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace QuietPrefix
variable (w : QuietPrefix P Q i a)
include w

theorem calm (l : y≤a) (c : Calm P i y) : Calm Q i y := by
  constructor
  · intro j g e d h
    rw [←w.eq l] at g e ⊢
    rw [←w.eq (by omega : j≤a)] at h ⊢
    exact c.first g e d h
  intro j r hr g e d t
  rw [←w.eq l] at g e ⊢
  rw [←w.eq (by omega : j≤a)]
  exact c.high hr g e d (t.same (fun _ _ n => w.eq (by omega) _))

theorem watch (ta : t≤a) (z : Watch P i t) : Watch Q i t := by
  refine .ofChecks ?_ ?_ ?_
  · intro y r e n hr hit
    have ya := Nat.le_of_not_gt (fun h => w.halt h n hr hit)
    rw [←w.eq ya] at hit
    have g := z.stem e (Nat.le_trans ya w.left.le) hr hit
    rw [←w.eq w.left.base]
    exact ⟨g.1,fun _ h l => (w.eq w.left.base _).symm.trans (g.2 h l)⟩
  · intro h
    obtain ⟨l,v⟩ := z.zone (fun b => h (w.capAt ta (Nat.succ_pos 0) b))
    exact ⟨_,w.forbid ta v⟩
  intro s u l tu v
  have h := w.flip.ends v
  have g := w.flip.incident v
  exact Calm.interior (fun _ y c => w.calm (Nat.le_trans c h) (g.calm z tu y c))

theorem bed (ta : t≤a) (z : Bed P i t) : Bed Q i t :=
  ⟨z.toLocalBlock.copy (take_same _ z.le (Nat.le_trans ta w.right.le)
    (fun _ h => w.eq (Nat.le_trans h ta))),w.wallAt ta z.wall,w.watch ta z.watch⟩

end QuietPrefix

theorem QuietPrefix.restrict (m : P.Marked) (l : Wall P b a) (c : Capped P b 1 a) (bi : b≤i) (ia : i≤a) :
    QuietPrefix P (P.take a) i a := by
  have n : (P.take a).n=a := Nat.min_eq_left l.le
  refine ⟨l.mono bi ia,⟨ia,by omega,fun _ g h => False.elim (by omega)⟩,?_,
    fun _ _ g h => False.elim (by omega),fun _ g r => (P.take_p g r).symm⟩
  intro y r h n hr hit
  rcases Nat.eq_or_lt_of_le bi with k|k
  · rw [←k] at hit;exact c h n hr hit
  have := l.limit m h n (by omega : 0<r) (by omega);omega

theorem QuietPrefix.extend (v : Pre U Q) (m : Q.Marked)
    (l : Wall Q b U.n) (c : Capped Q b 1 U.n) (bi : b≤i) (ia : i≤U.n) :
    QuietPrefix U Q i U.n := by
  refine ⟨.endAt _ ia,l.mono bi ia,fun _ _ g h => False.elim (by omega),?_,fun _ h => v.eq h⟩
  intro y r hy n hr hit
  rcases Nat.eq_or_lt_of_le bi with k|k
  · rw [←k] at hit;exact c hy n hr hit
  have := l.limit m hy n (by omega : 0<r) (by omega)
  omega

end BM.Table
