import BMRegion
/-!
Executable insertion. Old columns strictly after a shift once. Their
edges are translated at threshold a or a+1, according to whether this
edge belongs to the redirected block.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

def limit (P : Table h) (a t l i r : Nat) : Nat :=
  if i ≤ l ∧ ¬(i = l ∧ r = (P.take l).top ∧ (P.take l).Except a t) then a else a+1

def separate (P : Table h) (a t l : Nat) := build h (P.n+1) fun j r =>
  if j ≤ a then P.p j r
  else if j = a+1 then (if r ≤ t then a else P.p a r)
  else move (P.limit a t l (j-1) r) 1 (P.p (j-1) r)

structure Split (P Q : Table h) (a t l : Nat) : Prop extends Divider P a t l where
  len : Q.n = P.n+1
  old : ∀ {i}, i ≤ a → ∀ r, Q.p i r = P.p i r
  tip : ∀ r, 0 < r → Q.p (a+1) r = if r ≤ t then a else P.p a r
  shift : ∀ {i}, a < i → i ≤ P.n → ∀ r, 0 < r →
    Q.p (i+1) r = move (P.limit a t l i r) 1 (P.p i r)

theorem Divider.run (w : Divider P a t l) : Split P (P.separate a t l) a t l := by
  have hh := w.hh
  have hl := w.le
  have ha := w.lt
  have hp := w.pos
  refine ⟨w,rfl,?_,?_,?_⟩
  · intro i hi r
    by_cases e : i = 0
    · simp [e]
    by_cases e : r = 0
    · simp [e]
    by_cases hr : h < r
    · rw [above _ hr,above _ hr]
    unfold separate
    rw [build_p (by omega) (by omega) (by omega)]
    · rw [if_pos hi]
    rw [if_pos hi]
    exact P.lt (by omega) _
  · intro r hr
    by_cases he : h < r
    · rw [if_neg (by omega : ¬ r ≤ t),above _ he,above _ he]
    unfold separate
    rw [build_p (by omega) hr (by omega)]
    · simp [Nat.not_succ_le_self]
    simp only [Nat.not_succ_le_self,↓reduceIte]
    split
    · omega
    exact Nat.lt_succ_of_le (P.le _ _)
  intro i hi hi' r hr
  by_cases he : h < r
  · rw [above _ he,above _ he,move_lt]
    unfold limit;split <;> omega
  unfold separate
  rw [build_p (by omega) hr (by omega)]
  · rw [if_neg (by omega : ¬i+1 ≤ a),if_neg (by omega : ¬i+1 = a+1),Nat.add_sub_cancel]
  rw [if_neg (by omega : ¬i+1 ≤ a),if_neg (by omega : ¬i+1 = a+1),Nat.add_sub_cancel]
  exact Nat.lt_of_le_of_lt (move_high _ _ _) (Nat.add_lt_add_right (P.lt (by omega) _) _)

namespace Split

theorem low (w : Split P Q a t l) (hr : 0 < r) (ht : r ≤ t) : Q.p (a+1) r = a := by
  rw [w.tip _ hr,if_pos ht]

theorem high (w : Split P Q a t l) (hr : t < r) : Q.p (a+1) r = P.p a r := by
  rw [w.tip _ (by omega : 0 < r),if_neg (by omega : ¬r ≤ t)]

theorem inner (w : Split P Q a t l) (hi : a < i) (hi' : i < l) (hr : 0 < r) :
    Q.p (i+1) r = move a 1 (P.p i r) := by
  rw [w.shift hi (Nat.le_trans (Nat.le_of_lt hi') w.le) _ hr]
  simp [limit,Nat.le_of_lt hi',Nat.ne_of_lt hi']

theorem outer (w : Split P Q a t l) (hi : l < i) (hi' : i ≤ P.n) (hr : 0 < r) :
    Q.p (i+1) r = move (a+1) 1 (P.p i r) := by
  rw [w.shift (Nat.lt_trans w.lt hi) hi' _ hr]
  simp [limit,Nat.not_le_of_lt hi]

theorem last (w : Split P Q a t l) (hr : 0 < r) :
    Q.p (l+1) r =
      if r = (P.take l).top ∧ (P.take l).Except a t then a else move a 1 (P.p l r) := by
  have hl : (P.take l).n = l := by rw [take_n,Nat.min_eq_left w.le]
  rw [w.shift w.lt w.le _ hr]
  by_cases e : r = (P.take l).top ∧ (P.take l).Except a t
  · have d := e.2.1
    have live : (P.take l).Live := by unfold Live;omega
    rw [live.root_eq,hl,P.take_p (Nat.le_refl _),←e.1] at d
    simp [limit,e.1,e.2,show P.p l (P.take l).top = a from e.1 ▸ d,move_lt (Nat.lt_succ_self _)]
  simp [limit,e]

theorem twin (w : Split P Q a t l) :
    Twin (P.take l) (Q.take (l+1)) a t := by
  have h1 : (P.take l).n = l := by rw [take_n,Nat.min_eq_left w.le]
  have h2 : (Q.take (l+1)).n = l+1 := by rw [take_n,Nat.min_eq_left (by
    rw [w.len];exact Nat.add_le_add_right w.le _)]
  have ha := w.lt
  refine ⟨w.pos,by omega,by omega,?_,?_,?_,?_⟩
  · intro i hi r
    rw [Q.take_p (by omega : i ≤ l+1),P.take_p (by omega : i ≤ l),w.old hi]
  · intro r hr
    rw [Q.take_p (by omega : a+1 ≤ l+1),P.take_p (by omega : a ≤ l),w.tip _ hr]
  · intro i hi hi' r hr
    rw [Q.take_p (by omega : i+1 ≤ l+1),P.take_p (by omega : i ≤ l),w.inner hi (by omega) hr]
  intro r hr
  rw [h1,h2,Q.take_p (Nat.le_refl _),P.take_p (Nat.le_refl _),w.last hr]

theorem slot (w : Split P Q a t l) : Slot P Q a t l (l+1) := by
  have hl := w.le
  have ha := w.lt
  have hq := w.len
  refine ⟨w.base,by omega,hl,by omega,by omega,fun e => (w.old e.le _).symm,?_⟩
  intro u hu hv r hr
  have hi : l < l+u := by omega
  have he : l+u ≤ P.n := by omega
  rw [show l+1+u=l+u+1 by omega,w.outer hi he hr]
  by_cases hy : P.p (l+u) r ≤ l
  · have le := w.edge w.ord.marked hi he hr hy
    rw [move_lt (by omega : P.p (l+u) r < a+1)]
    apply Link.fixed
    rcases Nat.eq_or_lt_of_le le with e|e
    · exact .inr ⟨e,.inr (Nat.le_of_not_gt fun ht => w.late hi ht e)⟩
    exact .inl e
  rw [move_ge (by omega : a+1 ≤ P.p (l+u) r)]
  exact .inr ⟨P.p (l+u) r-l,by omega,by omega,by omega⟩

end Split
end BM.Table
