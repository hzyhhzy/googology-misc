import ParenParallelBlock
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- The two internal tests for a single column. At a wall on its
left these are equivalent to the relative interval tests. -/
structure Calm (P : Table h) (i x : Nat) : Prop where
  first : ∀ ⦃y⦄, i≤P.p x 1 → P.p x 1<y → y<x → i≤P.p y 1 → P.p x 1≤P.p y 1
  high : ∀ ⦃y r⦄, 1<r → i≤P.p x r → P.p x r<y → y<x →
    Chain P (r-1) x y → P.p x r≤P.p y r

theorem Calm.interior (v : ∀ ⦃x⦄, a<x → x≤l → Calm P i x) : Interior P i a l :=
  ⟨fun _ _ u n g _ t m f => (v u n).first g m t f,
    fun _ _ _ u n h => (v u n).high h⟩

theorem Interior.calm (v : Interior P i a l)
    (w : Wall P i a) (u : a<x) (n : x≤l) (l0 : l≤P.n) : Calm P i x := by
  have e := Nat.le_trans n l0
  refine ⟨?_,fun _ _ => v.higher u n⟩
  intro y z l t g
  by_cases h : y≤a
  · exact Nat.le_trans (w.edge u e (by omega)) g
  exact v.first u n z (by omega) t l g

theorem Ordinary.calm (o : P.Ordinary) (n : x≤P.n) (i : Nat) : Calm P i x := by
  constructor
  · intro y _ l t _
    exact o.inside n (.one _ _ _) l (Nat.le_of_lt t)
  intro y r h _ l _ c
  have d : Chain P (r-1+1) x (P.p x r) := by rw [Nat.sub_add_cancel (by omega : 0<r)];exact .one _ _ _
  have u := o.interval n d c (Nat.le_of_lt l)
  rw [Nat.sub_add_cancel (by omega : 0<r)] at u
  exact (u.next (Nat.ne_of_gt l)).le

theorem Calm.pre (v : Calm P i x) (d : Pre P Q) (n : x≤P.n) : Calm Q i x := by
  constructor
  · intro y h l t e
    rw [←d.eq n] at h l ⊢
    rw [←d.eq (by omega : y≤P.n)] at e ⊢
    exact v.first h l t e
  intro y r h l t u c
  rw [←d.eq n] at l t ⊢
  rw [←d.eq (by omega : y≤P.n)]
  exact v.high h l t u (c.cut d n)

theorem Focus.calm (w : Focus P x) (l : y<x) (i : Nat) : Calm P i y :=
  ((w.prior l).calm (by rw [take_n];have := w.le;omega : y≤(P.take y).n) i).pre
    (P.take_pre _) (by rw [take_n];have := w.le;omega)

theorem Skip.underCalm (w : Skip P x b m u) (v : Calm P i x) : u<i := by
  by_cases e : i≤u
  · have h := v.high w.row (by rw [w.edge];exact e) (by rw [w.edge];exact w.ub) w.bx w.xb
    rw [w.edge] at h;exact False.elim (Nat.not_le_of_lt w.low h)
  omega

end BM.Table
