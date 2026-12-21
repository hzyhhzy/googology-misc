import ParenGraftPower
/-!
Breakpoints on the penultimate row of the skipped edge.
P is the standard table obtained with the weak upper suffix.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Ordinary.route (o : P.Ordinary) (hr : 0<r) (hx : x≤P.n)
    (c : Chain P r x y) (d : Chain P (r-1) x z) (hz : y≤z) : Chain P r z y := by
  have eq := Nat.sub_add_cancel hr
  have e : Chain P (r-1+1) x y := by rw [eq];exact c
  have q := o.interval hx e d hz
  rw [eq] at q;exact q

def Station (P : Table h) (m u i : Nat) :=
  u≤i ∧ Chain P (m-1) P.n i ∧ P.p i m<u

instance : Decidable (P.Station m u i) := by unfold Station;infer_instance

structure Route (P : Table h) (m t u : Nat) : Prop where
  good : P.Good
  high : 1<m
  height : m≤h
  pos : 0<t
  link : Chain P m u t
  length : u<P.n
  path : Chain P (m-1) P.n u
  tie : P.Tie (m-1) t P.n
  avoid : ∀ ⦃x r⦄, P.child u P.n≤x → x≤P.n → 0<r → t≤P.p x r → u≤P.p x r

namespace Route

theorem tu (w : Route P m t u) : t≤u := w.link.le
theorem up (w : Route P m t u) : 0<u := Nat.lt_of_lt_of_le w.pos w.tu
theorem row (w : Route P m t u) : 0<m := Nat.lt_trans (by omega) w.high
theorem ord (w : Route P m t u) : P.Ordinary := w.good.ordinary
theorem mp (w : Route P m t u) : P.Marked := w.ord.marked
theorem way (w : Route P m t u) : Chain P 1 P.n u :=
  w.mp.mono (Nat.le_refl _) w.path (by have := w.high;omega)
theorem child (w : Route P m t u) : Branch P u P.n (P.child u P.n) :=
  w.way.branch w.length
theorem toT (w : Route P m t u) : Chain P (m-1) P.n t :=
  w.path.trans (w.mp.mono (Nat.le_of_lt w.length) w.link (Nat.sub_le _ _))
theorem first (w : Route P m t u) : P.Station m u u :=
  ⟨Nat.le_refl _,w.path,P.lt w.up _⟩
theorem last (w : Route P m t u) : P.Station m u P.n :=
  ⟨Nat.le_of_lt w.length,.refl _,by
    rw [w.tie m (by have := w.high;omega)]
    exact Nat.lt_of_lt_of_le (P.lt w.pos _) w.tu⟩
theorem fromT (w : Route P m t u) (c : P.Station m u i) : Chain P (m-1) i t :=
  w.toT.squeeze c.2.1 (Nat.le_trans w.tu c.1)
theorem fromU (w : Route P m t u) (c : P.Station m u i) : Chain P (m-1) i u :=
  w.path.squeeze c.2.1 c.1

theorem weak (w : Route P m t u) (c : P.Station m u i) (gt : u<i) : P.p i m<t := by
  have d := w.mp.mono (Nat.le_refl _) c.2.1 (by have := w.high;omega : 1≤m-1)
  exact Nat.lt_of_not_ge fun l => Nat.not_le_of_lt c.2.2
    (w.avoid (w.child.low d gt) d.le w.row l)

theorem atRow (w : Route P m t u) (c : P.Station m u i) (gt : u<i) :
    P.p i m=P.p t m := by
  have hi := c.2.1.le
  have a := w.weak c gt
  have b := w.ord.route w.row hi (.one _ _ _) (w.fromT c) (Nat.le_of_lt a)
  have e := w.ord.route w.row (Nat.le_refl _) (.one _ _ _) c.2.1
    (Nat.le_trans (Nat.le_of_lt w.last.2.2) c.1)
  have l := (e.next (by have := w.last.2.2;omega)).le
  rw [w.tie m (by have := w.high;omega)] at l
  exact Nat.le_antisymm (b.next (by omega)).le l

theorem same (w : Route P m t u) (c : P.Station m u i) (gt : u<i) : P.Tie (m-1) t i := by
  rcases Nat.eq_or_lt_of_le c.2.1.le with e|l
  · rw [e];exact w.tie
  have p := w.high
  have hh := w.height
  have f : P.Pair (m-1) t i := ⟨by omega,w.pos,by have := w.tu;omega,c.2.1.le,w.fromT c,
    by rw [Nat.sub_add_cancel w.row,w.atRow c gt]⟩
  have g : P.Pair (m-1) i P.n := ⟨by omega,by omega,l,Nat.le_refl _,c.2.1,
    by rw [w.tie _ (by omega),f.eq]⟩
  intro s hs
  induction s using Nat.strongRecOn with
  | ind s ih =>
    apply Nat.le_antisymm
    · exact (w.good.order (Nat.zero_le _) f).lead _ hs fun _ hj hj' => ih _ hj' hj
    rw [←w.tie _ hs]
    exact (w.good.order (Nat.zero_le _) g).lead _ hs fun _ hj hj' =>
      (w.tie _ hj).trans (ih _ hj' hj).symm

end Route
end BM.Table
