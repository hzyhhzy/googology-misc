import ParenHingeGuard
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

/-- Only an added power column is permitted to repeat a position
number outside its private interval. Such a column has no users. -/
structure Auxiliary (P : Table h) (j : Nat) : Prop where
  short : P.control j≤1
  unused : Capped P j 0 j

theorem Auxiliary.leaf (e : Auxiliary P j) (jx : j<x) (n : x≤P.n) (c : Chain P 1 x j) :
    False := by
  obtain ⟨y,w,l,h⟩ := c.direct jx
  exact e.unused l (Nat.le_trans w.le n) (by omega : 0<1) h

def capacity (N k : Nat) := 2^(N-k-1)

structure Seats (P : Table h) (c : Nat → Nat) (N : Nat) : Prop where
  range : ∀ ⦃i⦄, 0<i → i≤P.n → 0<c i ∧ c i≤N
  mono : ∀ ⦃i j⦄, 0<i → i≤j → j≤P.n → c i≤c j
  room : ∀ ⦃i j⦄, 0<i → i≤j → j≤P.n → c i=c j → j+1-i≤capacity N (c i)

/-- Different original positions may now belong to the same private
interval. Only repetition beyond the end of an interval needs an
explanation. This allows the entire retained tree at a weak return
to be treated as a single interval. -/
structure Palette (P : Table h) (f c : Nat → Nat) (N : Nat) : Prop extends Seats P c N where
  aux : ∀ ⦃i j⦄, 0<i → i<j → j≤P.n → f i<j → c i=c j → Auxiliary P j

structure MarkedState (P : Table h) (f c : Nat → Nat) (N : Nat) : Prop where
  mark : P.Marked
  tended : Tended P f
  palette : Palette P f c N

theorem Seats.suffix (w : Seats P c' N) (hi : 0<i) (n : i≤P.n)
    (lo : N≤c' i+k) : P.n+1-i≤2^k := by
  induction k generalizing i with
  | zero =>
    have l := w.mono hi n (Nat.le_refl _)
    have lim := (w.range (by omega) (Nat.le_refl _)).2
    have e := w.room hi n (Nat.le_refl _) (by omega)
    rw [capacity,show N-c' i-1=0 by omega] at e;exact e
  | succ k ih =>
    have nn := Nat.zero_le (2^k)
    rw [Nat.pow_succ]
    by_cases soon : N≤c' i+k
    · have := ih hi n soon;omega
    by_cases u : i+2^k≤P.n
    · have e := w.mono hi (Nat.le_add_right _ _) u
      have g : c' i≠c' (i+2^k) := by
        intro h
        have v := w.room hi (Nat.le_add_right _ _) u h
        rw [capacity,show N-c' i-1=k by omega] at v
        omega
      have := ih (by omega) u (by omega)
      omega
    omega

theorem Seats.bound (w : Seats P c' N) : P.n≤2^(N-1) := by
  by_cases e : 0<P.n
  · have g := w.range (by omega : 0<1) e
    have z := w.suffix (by omega : 0<1) e (by omega : N≤c' 1+(N-1))
    omega
  exact Nat.le_trans (Nat.le_of_not_gt e) (Nat.zero_le _)

end BM.Table
