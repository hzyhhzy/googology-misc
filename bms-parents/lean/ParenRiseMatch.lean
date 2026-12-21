import ParenRiseLead
/-!
If a comparison of descendant streams first failed in
the lifted row, its matching column on the left would itself
have been eligible.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

namespace Launch

theorem through (w : Launch P n t m x) (ok : Inspect n t m r a b)
    (p : P.Pair r a b) (tie : P.Tie r a b) (hx : b<x) (hn : n≤b)
    (c : Chain P (m-1) x b) (low : P.p t m<a) :
    t<a ∧ Chain P (m-1) a t := by
  have hh := w.high
  have lt := Nat.lt_of_lt_of_le w.before hn
  have y := w.bloom.middle hx c lt
  have ym := w.mp.mono p.le y (Nat.sub_le m 1)
  have z := (y.next (Nat.ne_of_gt lt)).le
  have e := p.eq
  have ta : t<a := by
    by_cases l : r < m
    · have h := w.mp.row_le p.le (show r+1≤m by omega)
      have := P.lt p.pos (r+1);omega
    have d := w.mp.mono p.le p.path (by omega : m≤r)
    by_cases g : a ≤ t
    · have at' := d.squeeze y g
      have ne : t≠a := by unfold Inspect at ok;have := w.before;omega
      have := (at'.next ne).le;omega
    omega
  refine ⟨ta,?_⟩
  by_cases l : m-1≤r
  · exact ym.squeeze (w.mp.mono p.le p.path l) (Nat.le_of_lt ta)
  apply Chain.step
  rw [←tie (m-1) (by omega)]
  exact ym.next (Nat.ne_of_gt lt)

theorem defeat (w : Launch P n t m (b+d)) (ok : Inspect n t m r a b)
    (p : P.Pair r a b) (tie : P.Tie r a b) (hd : 0<d) (h : n≤b)
    (st : P.Stream b d) (mt : P.Match a b d)
    (edge : ∀ s, 0<s → s<m → P.p (b+d) s=move a (b-a) (P.p (a+d) s)) :
    t≤move a (b-a) (P.p (a+d) m) := by
  have hh := w.high
  have ab := p.lt
  have bn := Nat.lt_of_lt_of_le w.before h
  have rv := (w.order h ok p).next tie
  apply Nat.le_of_not_gt
  intro bad
  have small : P.p (a+d) m<a := by unfold move at bad;split at bad <;> omega
  rw [move_lt small] at bad
  have low := rv _ hd w.up st mt _ w.crown.row edge
  rw [w.cell,move_lt small] at low
  have path : t<a ∧ Chain P (m-1) (a+d) t := by
    rcases mt.follow ab w.path (by omega) hd (edge _ (by omega) (by omega)) bn with ⟨l,g⟩|e
    · obtain ⟨lt,pa⟩ := w.through ok p tie (by omega) h l (by omega)
      exact ⟨lt,g.trans pa⟩
    exact e
  have ai : n≤a := by have := path.1;unfold Inspect at ok;omega
  have le : a+d ≤ P.n := by have := w.up;omega
  have safe : ∀ s, m ≤ s → P.p (a+d) s < a := fun s hs =>
    Nat.lt_of_le_of_lt (w.mp.row_le le hs) small
  apply w.reject (by omega : n≤a+d) (by omega) path.2 bad
  intro s hs eq
  rw [←move_lt (safe s (by omega)) (b-a)]
  apply rv _ hd w.up st mt _ (by omega)
  intro j hj hj'
  rcases Nat.lt_or_ge j m with l|l
  · exact edge _ hj l
  rw [move_lt (safe _ l)]
  exact eq _ (by omega) hj'

end Launch
end BM.Table
