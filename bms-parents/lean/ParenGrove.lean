import ParenSeverBlock
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- The interval following a raised column. The optional final
column has only a first-row edge back to its root. -/
structure Grove (P Q : Table h) (x b m u q l : Nat) : Prop where
  ub : u<b
  block : LocalBlock Q (b+1) l
  last : (q=l ∧ Q.control q=m ∧ Q.p q m=u) ∨
    (q=l+1 ∧ Q.control q=1 ∧ Q.p q 1=b+1)
  first : ∀ ⦃y j⦄, b<y → y≤l → b<Q.p y 1 → Q.p y 1<j → j<y → Q.p y 1≤Q.p j 1
  ext : ∀ ⦃y r⦄, b<y → y≤l → 0<r → Q.p y r≤b →
    (Q.p y r=u ∧ r≤m) ∨ (Q.p y r<u ∧ (0<Q.p y r → ∃ z, b<z ∧ z<x ∧ P.p z r=Q.p y r))

namespace Grove
variable (w : Grove P Q x b m u q l)
include w

theorem bound : b<l ∧ l≤q ∧ q≤l+1 := by
  have := w.block.base
  rcases w.last with e|e <;> omega

theorem external (by0 : b<y) (yq : y≤q) (hr : 0<r) (low : Q.p y r≤b) (pos : 0<u) :
    (Q.p y r=u ∧ r≤m) ∨ (Q.p y r<u ∧ (0<Q.p y r → ∃ z, b<z ∧ z<x ∧ P.p z r=Q.p y r)) := by
  rcases Nat.lt_or_ge l y with e|e
  · have := w.bound
    obtain g|⟨_,t,d⟩ := w.last
    · omega
    have h : y=q := by omega
    rw [h] at low ⊢
    by_cases a : r=1
    · rw [a,d] at low;omega
    rw [Q.above_control (by omega : Q.control q<r)]
    exact .inr ⟨pos,fun k => False.elim (by omega)⟩
  exact w.ext by0 e hr low

theorem line (l0 : b+1<y) (n : y≤q) : b+1≤Q.p y 1 := by
  rcases Nat.lt_or_ge l y with e|e
  · rcases w.last with a|⟨h,_,g⟩
    · omega
    rw [show y=q by omega,g];exact Nat.le_refl _
  exact w.block.line l0 e

theorem highTarget (ui : u<i) (by0 : b<y) (yq : y≤q) (hr : 0<r) (lo : i≤Q.p y r)
    (pos : 0<u) : b<Q.p y r := by
  apply Nat.lt_of_not_ge
  intro a
  rcases w.external by0 yq hr a pos with h|h <;> omega

theorem calm (pos : 0<u) (ui : u<i) (by0 : b<y) (yq : y≤q) : Calm Q i y := by
  constructor
  · intro j h e k _
    have a := w.highTarget ui by0 yq (by omega : 0<1) h pos
    rcases Nat.lt_or_ge l y with g|g
    · rcases w.last with u|⟨_,_,d⟩
      · omega
      rw [show y=q by omega,d] at e ⊢
      exact w.line e (by omega)
    exact w.first by0 g a e k
  intro j r hr h e k c
  have a := w.highTarget ui by0 yq (by omega : 0<r) h pos
  have yl : y≤l := by
    rcases w.last with u|⟨_,t,_⟩
    · omega
    by_cases z : y=q
    · rw [z,Q.above_control (by omega : Q.control q<r)] at a;omega
    omega
  exact w.block.high (by omega) k yl hr e c

end Grove

end BM.Table
