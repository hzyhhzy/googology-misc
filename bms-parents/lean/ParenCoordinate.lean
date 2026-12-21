import ParenMarkedStep
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {L M : Nat → Nat → Prop}

/-- A partial order isomorphism on the addresses in use.
Only on the copied interval do we prescribe its formula. -/
structure Coordinate (p q : Nat) (L : Nat → Nat → Prop) : Prop where
  zero : L 0 0
  atPos : ∀ ⦃u⦄, 0<u → L (p+u) (q+u)
  comp : ∀ ⦃i j x y⦄, L i j → L x y → (i≤x ↔ j≤y)

namespace Coordinate

theorem flip (c : Coordinate p q L) : Coordinate q p (fun y x => L x y) :=
  ⟨c.zero,fun _ h => c.atPos h,fun _ _ _ _ a b => (c.comp a b).symm⟩

theorem after (c : Coordinate p q L) (u : Nat) : Coordinate (p+u) (q+u) L :=
  ⟨c.zero,fun v h => by rw [Nat.add_assoc,Nat.add_assoc];exact c.atPos (by omega),c.comp⟩

theorem lt (c : Coordinate p q L) (e : L i j) (b : L x y) : i<x ↔ j<y := by
  have := c.comp b e;omega

theorem eq (c : Coordinate p q L) (e : L i j) (b : L x y) : i=x ↔ j=y := by
  have := c.comp e b;have := c.comp b e;omega

theorem pos (c : Coordinate p q L) (e : L i j) : 0<i ↔ 0<j := c.lt c.zero e

theorem shift (c : Coordinate p q L) (e : L i j) (hi : p<i) : j=q+(i-p) :=
  (c.eq e (c.atPos (by omega : 0<i-p))).mp (by omega)

theorem moveEdge (c : Coordinate p q L) (e : L i j) (hu : 0<u) (v : Nat) :
    L (move (p+u) (p+v-(p+u)) i) (move (q+u) (q+v-(q+u)) j) := by
  have b := c.atPos hu
  rcases Nat.lt_or_ge i (p+u) with l|l
  · rw [move_lt l,move_lt ((c.lt e b).mp l)];exact e
  rw [move_ge l,move_ge ((c.comp b e).mp l)]
  have t := c.shift e (by omega)
  rw [show i+(p+v-(p+u))=p+(i-p+(v-u)) by omega,
      show j+(q+v-(q+u))=q+(i-p+(v-u)) by omega]
  exact c.atPos (by omega)

end Coordinate

structure Parallel (P Q : Table h) (p q : Nat) (L : Nat → Nat → Prop) : Prop
    extends Coordinate p q L where
  le : p≤P.n
  ge : q≤Q.n
  size : P.n+q=Q.n+p
  edge : ∀ ⦃u r⦄, 0<u → q+u≤Q.n → 0<r → L (P.p (p+u) r) (Q.p (q+u) r)

theorem Hinge.parallel (d : Hinge P Q a s p q) : Parallel P Q p q (Link a s p q 0) :=
  ⟨⟨.fixed (.zero _ _ _),fun _ u => .inner u,fun _ _ _ _ x y => x.mono y d.left d.right⟩,
    d.le,d.ge,d.size,fun _ _ hu hx hr => (d.tail hu hx _ hr).lower (Nat.zero_le _)⟩

end BM.Table
