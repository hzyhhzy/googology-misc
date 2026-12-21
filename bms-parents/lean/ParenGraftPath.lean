import ParenGraft
/-!
Transport the search for a nearest parent. At the boundary
the former anchor may agree only in its upper rows.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

namespace Graft


theorem anchor (w : Graft P i d j k t m s) (hr : r≤m+1) (co : Chain P r i z)
    (lt : z<t) : Chain P r t z := by
  have hn := Nat.le_trans (Nat.le_of_lt w.left) (Nat.le_trans w.dj w.endAt)
  cases r with
  | zero => exact .base _ (by omega)
  | succ r =>
    by_cases le : r<m
    · exact w.ord.interval hn co (w.ord.marked.mono hn w.link (by omega)) (by omega)
    have e : r=m := by omega
    subst r
    rcases w.joint with c|q
    · exact w.ord.interval hn co c (by omega)
    apply Chain.step
    rw [←q (m+1) (by omega)]
    exact co.next (by have := w.ti;omega)

theorem forward (w : Graft P i d j k t m s) (hr : 0<r) (c : Chain P r x z)
    (xj : x<j) (cx : Clean t i d x) (cz : Clean t i d z) (u : x=i → r≤m+1) :
    Chain (P.graft d j k t s) r (squash t d k x) (squash t d k z) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have := c.le
    rcases Nat.eq_or_lt_of_le c.le with e|lt
    · subst x;exact .refl _
    rcases cx with l|e|dx
    · rw [squash_lt w.td l,squash_lt w.td (by omega : z<t)]
      exact c.same fun _ _ h => w.old (by have := w.td;omega) _
    · subst x
      have l : z<t := by unfold Clean at cz;have := w.left;omega
      rw [squash_mid w.ti w.left,squash_lt w.td l]
      exact (w.anchor (u rfl) c l).same fun _ _ h => w.old (by have := w.td;omega) _
    rw [squash_hi _ _ dx]
    apply Chain.step
    rw [w.cell dx (by omega) hr (by omega)]
    have l := P.lt (by omega : 0<x) r
    exact ih _ l (c.next (by omega)) (by omega) (w.clean dx (by omega) hr (by omega))
      (fun h => Nat.le_succ_of_le (w.bound dx (by omega) hr (by omega) h))

theorem basic (w : Graft P i d j k t m s) (dx : d≤x) (xj : x≤j) :
    Chain (P.graft d j k t s) 1 (x+k-1) ((P.graft d j k t s).p (x+k) 1) := by
  rcases Nat.eq_or_lt_of_le dx with e|l
  · subst x;rw [w.start];exact w.branch.same fun _ _ hi =>
      w.old (by have := w.dp;omega) _
  have p := w.tree l xj
  have lt := P.lt (by omega : 0<x) 1
  have prev := w.ord x (Nat.le_trans xj w.endAt) 0
  rw [base] at prev
  rw [w.cell dx xj (by omega) (by have := w.cut;omega),show x+k-1=x-1+k by omega,
    ←squash_hi t k (by omega : d≤x-1)]
  exact w.forward (by omega) prev (by omega) (.inr (.inr (by omega))) (.inr (.inr p))
    (by have := w.left;omega)

theorem upper (w : Graft P i d j k t m s) (dx : d≤x) (xj : x≤j) (hr : 0<r)
    (lo : x=j → r+1≤s) :
    Chain (P.graft d j k t s) (r+1) ((P.graft d j k t s).p (x+k) r)
      ((P.graft d j k t s).p (x+k) (r+1)) := by
  rw [w.cell dx xj hr (by omega),w.cell dx xj (by omega) lo]
  have fc := w.clean dx xj hr (by omega)
  have lt := Nat.lt_of_lt_of_le (P.lt (by have := w.dp;omega : 0<x) r) xj
  have bd : P.p x r=i → r+1≤m+1 := fun e => Nat.succ_le_succ (w.bound dx xj hr (by omega) e)
  rcases w.free dx xj (by omega : 0<r+1) lo with g|⟨e,f,_,l,u,c⟩
  · exact w.forward (by omega) (w.ord _ (Nat.le_trans xj w.endAt) r) lt fc g bd
  subst x;subst s
  rw [Nat.add_sub_cancel] at c
  rw [squash_mid l (Nat.lt_trans u w.left)]
  have out := w.forward (by omega) c lt fc (.inr (.inl rfl)) bd
  rw [squash_mid w.ti w.left] at out
  exact out

theorem ordinary (w : Graft P i d j k t m s) : (P.graft d j k t s).Ordinary := by
  intro y hy r
  rw [graft_n] at hy
  rcases Nat.lt_or_ge y (d+k) with l|e
  · rw [w.old l,w.old l]
    exact (w.ord y (by have := w.frozen;omega) r).same fun _ _ hi =>
      w.old (by have := P.le y r;omega) _
  obtain ⟨x,dx,xj,rfl⟩ : ∃ x, d≤x ∧ x≤j ∧ y=x+k := ⟨y-k,by omega,by omega,by omega⟩
  by_cases lo : x=j → r+1≤s
  · by_cases hr : r=0
    · subst r;rw [base];exact w.basic dx xj
    exact w.upper dx xj (by omega) lo
  have eq : x=j := by omega
  subst x;rw [w.clear (by omega : s<r+1)];exact .zero _ _ _

end Graft
end BM.Table
