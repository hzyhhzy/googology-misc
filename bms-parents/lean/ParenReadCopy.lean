import ParenChargedBound
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Chart.restrict (v : Chart X Y a k f) (e : Pre A X) (l : a≤A.n) :
    Chart A (Y.take (A.n+k)) a k f := by
  have x := v.frontAt l e.le
  rw [e.take_eq] at x;exact x

theorem Positioned.restrict (v : Positioned X Y a m k f) (e : Pre A X) (l : a≤A.n) :
    Positioned A (Y.take (A.n+k)) a m k f := by
  refine ⟨v.toChart.restrict e l,v.atEnd,?_⟩
  intro r hr hp
  rw [Y.take_p (by omega : a+k≤A.n+k),v.highRow hr hp,e.eq l]

theorem Positioned.moveMap (v : Positioned X Y a m k f) (i d : Nat) :
    f (move a d i)=move (a+k) d (f i) := by
  rcases Nat.lt_trichotomy i a with e|e|e
  · have l := v.mono e v.source
    rw [v.atEnd] at l;rw [move_lt e,move_lt l]
  · subst i
    rw [v.atEnd,move_self,move_self]
    by_cases h : d=0
    · rw [h,Nat.add_zero,v.atEnd,Nat.add_zero]
    rw [v.shift (by omega)];omega
  rw [move_ge (Nat.le_of_lt e),v.shift (by omega),v.shift e,move_ge (by omega : a+k≤i+k)]
  omega

/-- A complete copy remains a slide when the shared background grows.
The high rows at the entrance are kept even if the low rows changed. -/
theorem Slide.readCopy (w : Slide A X a d m)
    (e : Pre A X) (v : Positioned X Y a m k f)
    (dm : 0<d) (hm : 0<m) :
    Slide (Y.take (A.n+k)) Y (a+k) d m := by
  have p := w.pos
  have le := w.le
  have hn := v.len
  rw [w.len] at hn
  have z := v.restrict e le
  refine ⟨by omega,by rw [z.len];omega,by rw [z.len];omega,?_,?_,?_,?_⟩
  · intro i r h;exact (Y.take_p (by omega : i≤A.n+k) _).symm
  · intro r hr
    rw [show a+k+d=a+d+k by omega,v.outside (by omega : a<a+d) (by rw [w.len];omega)
      (by omega : 0<r),w.high hr,z.highRow hr (by omega)]
  · intro r hr
    have t := v.path (by rw [w.len];omega : a+d≤X.n) (w.low hr)
    rw [v.shift (by omega : a<a+d),v.atEnd,show a+d+k=a+k+d by omega] at t
    exact t
  intro x hx hn' r
  rw [z.len] at hn'
  by_cases eq : r=0
  · rw [eq,base,base,move_ge (by omega : a+k≤x-1)];omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k≤x)
  rw [Nat.add_comm k i,show i+k+d=i+d+k by omega,v.outside (by omega : a<i+d)
    (by rw [w.len];omega) (by omega : 0<r),w.copy (by omega : a<i) (by omega),
    z.outside (by omega : a<i) (by omega) (by omega : 0<r),v.moveMap]

end BM.Table
