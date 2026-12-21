import ParenNear
/-!
Locate the first offending row and the last bypassed column b.
At row r the anchor may be raised to u. In row r-1 the path
from x reaches b before u.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat}

def missRow (P : Table h) (x : Nat) :=
  first (fun r => decide (¬ Nearby P x r)) h

def missed (P : Table h) (x r : Nat) :=
  lastHit (fun b => decide (Bypass P x r b)) (x-1)

structure Skip (P : Table h) (x b r u : Nat) : Prop extends Focus P x where
  row : 1 < r
  hh : r ≤ h
  early : ∀ s, 0 < s → s < r → Nearby P x s
  edge : P.p x r = u
  path : Chain P (r-1) (P.p x (r-1)) b
  ub : u < b
  low : P.p b r < u
  latest : ∀ i, b < i → i < x → Chain P (r-1) x i → u ≤ P.p i r

namespace Skip

theorem find (w : Focus P x) (gap : P.gapStart x = 0) (no : ¬(P.take x).Ordinary) :
    Skip P x (P.missed x (P.missRow x)) (P.missRow x) (P.p x (P.missRow x)) := by
  let r := P.missRow x
  have pos : r ≠ 0 := by
    intro ne
    apply no
    apply w.ordinary_iff.mpr
    intro i hi ih
    by_cases e : Nearby P x i
    · exact e
    exact False.elim (BM.first.none ne hi ih (decide_eq_true e))
  have nh : ¬ Nearby P x r := of_decide_eq_true (BM.first.hit pos)
  have one : 1 < r := by
    by_cases eq : r = 1
    · rw [eq] at nh;exact False.elim (w.gap_iff.mpr nh gap)
    omega
  have earlier : ∀ i, 0 < i → i < r → Nearby P x i := by
    intro i hi ih
    by_cases e : Nearby P x i
    · exact e
    exact False.elim (BM.first.earlier hi ih (decide_eq_true e))
  obtain ⟨v,t⟩ := (w.near_iff (by omega : 0 < r)).mp nh
  have lo := t.1.le
  have gt := t.2.1
  have := P.lt w.pos (r-1)
  have hv : v ≤ P.missed x r := lastHit.maximal (by omega) (by omega) (decide_eq_true t)
  have d : Bypass P x r (P.missed x r) := of_decide_eq_true
    (lastHit.hit (by omega : 0 < P.missed x r))
  refine ⟨w,one,BM.first.le _ _,earlier,rfl,d.1,d.2.1,d.2.2,?_⟩
  intro i hi hi' c
  change P.missed x r < i at hi
  change _ ≤ P.p i r
  apply Nat.le_of_not_gt
  intro low
  have h : Bypass P x r i := ⟨c.next (by omega),by omega,low⟩
  have y : i ≤ P.missed x r := lastHit.maximal (by omega) (by omega) (decide_eq_true h)
  omega

theorem ux (w : Skip P x b r u) : 0 < u := Nat.lt_of_le_of_lt (Nat.zero_le _) w.low

theorem bx (w : Skip P x b r u) : b < x :=
  Nat.lt_of_le_of_lt w.path.le (P.lt w.pos _)

theorem xb (w : Skip P x b r u) : Chain P (r-1) x b := .step w.path

theorem bu (w : Skip P x b r u) : Chain P (r-1) b u := by
  have c := w.mp.mono w.le (.one P r x) (Nat.sub_le r 1)
  rw [w.edge] at c
  exact c.squeeze w.xb (Nat.le_of_lt w.ub)

theorem back (w : Skip P x b r u) : Chain P r u (P.p b r) :=
  w.interval w.bx (by have := w.row;omega) (.one _ _ _) w.bu (Nat.le_of_lt w.low)

theorem under (w : Skip P x b r u) (hs : s < r) : Chain P s x b :=
  w.mp.mono w.le w.xb (by omega)

theorem firstPath (w : Skip P x b r u) : Chain P 1 x b := w.under w.row

theorem ordered_first (w : Skip P x b r u) : Chain P 1 (x-1) (P.p x 1) := by
  have n := w.early 1 (by omega) w.row
  unfold Nearby at n
  rw [show 1-1=0 by omega,P.base] at n
  exact n

theorem inside (w : Skip P x b r u) (hi : i < x) (z : Chain P 1 x i)
    (lt : i < y) (hy : y ≤ x) : i ≤ P.p y 1 := by
  have p := z.next (Nat.ne_of_gt hi)
  rcases Nat.eq_or_lt_of_le hy with e|l
  · rw [e];exact p.le
  have d := w.ordered_first.trans p
  have f := w.forest (by omega : x-1 < x) d (Nat.le_of_lt lt) (by omega : y ≤ x-1)
  exact (f.next (Nat.ne_of_gt lt)).le

theorem aimed (w : Skip P x b r u) (z : Segment P b x p l) (cap : Capped P b r p) :
    Aimed P (P.aim b r u p) b r u p :=
  (z.left.detached w.mp cap).aimed w.mp w.low w.ub (by have := w.row;omega) w.hh w.bu w.back

theorem top (w : Skip P x b r u) : r ≤ (P.take x).top := by
  apply Nat.le_of_not_gt
  intro lt
  have e := top_zero lt
  rw [w.len,P.take_p (Nat.le_refl _),w.edge] at e
  exact Nat.ne_of_gt w.ux e

end Skip
end BM.Table
