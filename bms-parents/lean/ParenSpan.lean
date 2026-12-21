import BMRepeatRank
import ParenRead
/-!
Across any sequence of crossed cuts, one can keep a copy of
the original prefix before the part that is still referenced.
The intervening columns need not form a tree or even a forest.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


/-- Every internal boundary has a first-row edge across it.
The interval consists of columns a+1 through z. -/
structure Span (P : Table h) (a z : Nat) : Prop where
  lt : a < z
  le : z ≤ P.n
  cross : ∀ ⦃i⦄, a < i → i < z → ∃ j, i < j ∧ j ≤ z ∧ a < P.p j 1 ∧ P.p j 1 ≤ i

/-- There are no later pointers into the open-left interval. -/
structure Wall (P : Table h) (a z : Nat) : Prop where
  base : a ≤ z
  le : z ≤ P.n
  edge : ∀ ⦃i⦄, z < i → i ≤ P.n → P.p i 1 ≤ z → P.p i 1 ≤ a

theorem Wall.stop (w : Wall P a z) (hi : z < i) (hi' : i ≤ P.n)
    (hy : a < y) (hy' : y ≤ z) (c : Chain P 1 i y) : False := by
  obtain ⟨j,cc,hj,hp,d⟩ := c.crossed (show y < z+1 by omega) (show z+1 ≤ i by omega)
  have hi'' : j ≤ P.n := by
    have := cc.le
    omega
  have := w.edge (by omega : z < j) hi'' (by omega)
  have := d.le
  omega

theorem Wall.limit (w : Wall P a z) (mp : P.Marked) (hi : z < i) (hi' : i ≤ P.n)
    (hr : 0 < r) (hy : P.p i r ≤ z) : P.p i r ≤ a :=
  Nat.le_of_not_gt fun gt => w.stop hi hi' gt hy (mp.first hi' hr)

theorem Span.force (w : Span P a z) (v : Wall P i j)
    (lo : i ≤ a) (lt : a < j) : z ≤ j := by
  by_cases e : j < z
  · obtain ⟨x,hx,hz,hy,hy'⟩ := w.cross lt e
    have := v.edge hx (Nat.le_trans hz w.le) hy'
    omega
  omega

theorem Span.map {g : Nat → Nat} (w : Span P a z) (e : Emb P Q g)
    (ha : g (a+1) = b+1) : Span Q b (g z) := by
  have sz := w.le
  have first := w.lt
  have h0 := e.weak (show a+1 ≤ z by omega) sz
  refine ⟨by omega,e.size sz,?_⟩
  intro i hi hi'
  obtain ⟨d,hd,hd',hd''⟩ : ∃ d, a < d ∧ d < z ∧ g d ≤ i ∧ i < g (d+1) := by
    have helper : ∀ k, a+1 ≤ k → k ≤ z → i < g k →
        ∃ d, a < d ∧ d < z ∧ g d ≤ i ∧ i < g (d+1) := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro m hk h
        have : a+1 ≠ k+1 := by intro e';rw [←e'] at h;omega
        by_cases le : g k ≤ i
        · exact ⟨k,by omega,by omega,le,h⟩
        exact ih (by omega) (by omega) (by omega)
    exact helper z (by omega) (by omega) hi'
  obtain ⟨y,hy,hy',hp,hp'⟩ := w.cross hd hd'
  have u := e.weak (show d+1 ≤ y by omega) (Nat.le_trans hy' sz)
  have ub := e.weak hy' sz
  have l := e.weak (show a+1 ≤ P.p y 1 by omega) (Nat.le_trans hp' (by omega : d ≤ P.n))
  have f := e.weak hp' (by omega : d ≤ P.n)
  obtain ⟨j,c,hj,hl,cd⟩ := (e.hit (Nat.le_trans hy' sz) 1).crossed
    (show g (P.p y 1) < i+1 by omega) (by omega)
  have := c.le
  have := cd.le
  exact ⟨j,by omega,by omega,by omega,by omega⟩

theorem Chain.span (c : Chain P 1 z (a+1)) (hz : z ≤ P.n) : Span P a z := by
  have := c.le
  refine ⟨by omega,hz,?_⟩
  intro i hi hi'
  obtain ⟨j,d,hj,hp,e⟩ := c.crossed (show a+1 < i+1 by omega) (by omega)
  have := d.le
  have := e.le
  exact ⟨j,by omega,by omega,by omega,by omega⟩

theorem Span.head (w : Span P a z) (ha : a+1 < z) :
    ∃ j, a+1 < j ∧ j ≤ z ∧ P.p j 1 = a+1 := by
  obtain ⟨j,hj,m,hq,r⟩ := w.cross (by omega : a < a+1) ha
  exact ⟨j,hj,m,by omega⟩

theorem Span.last (w : Span P a z) (ha : a+1 < z) : a < P.p z 1 := by
  obtain ⟨j,hj,m,hq,_⟩ := w.cross (by omega : a < z-1) (by omega)
  rwa [show j = z by omega] at hq

end BM.Table
