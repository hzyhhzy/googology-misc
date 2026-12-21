import ParenGateInside
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

variable {L M : Nat → Nat → Prop}

theorem Parallel.stretch (w : Parallel P Q p q L)
    (s : Seats P c' N) (ha : 0<a) (ap : a≤p) (aq : a≤q)
    (before : ∀ ⦃i⦄, 0<i → i<a → c' i<c' a)
    (after : ∀ ⦃i⦄, p<i → i≤P.n → c' a<c' i)
    (space : q+1-a≤capacity N (c' a)) :
    Seats Q (joinColors p q (setBlock c' a (c' a)) c') N := by
  have n := w.le;have g := w.size;have f := w.ge
  have good ⦃i⦄ (hi : 0<i) (i0 : i≤q) : 0<min i a ∧ min i a≤P.n := by omega
  have e ⦃i⦄ (i0 : i≤q) : joinColors p q (setBlock c' a (c' a)) c' i=c' (min i a) := by
    rw [joinColors,if_pos i0,setBlock]
    split
    · rw [Nat.min_eq_left (by omega : i≤a)]
    rw [Nat.min_eq_right (by omega : a≤i)]
  have b ⦃i⦄ (hi : 0<i) (i0 : i≤q) : c' (min i a)≤c' a := s.mono (good hi i0).1 (by omega) (by omega)
  constructor
  · intro i hi u
    by_cases t : i≤q
    · rw [e t];exact s.range (good hi t).1 (good hi t).2
    rw [joinColors,if_neg t];exact s.range (by omega) (by omega)
  · intro i j hi l jn
    by_cases t : j≤q
    · rw [e (by omega : i≤q),e t]
      exact s.mono (good hi (by omega)).1 (by omega) (by omega)
    rw [show joinColors p q (setBlock c' a (c' a)) c' j=c' (p+(j-q)) from if_neg t]
    by_cases i0 : i≤q
    · rw [e i0]
      exact Nat.le_trans (b hi i0) (Nat.le_of_lt (after (by omega) (by omega)))
    rw [joinColors,if_neg i0]
    exact s.mono (by omega) (by omega) (by omega)
  intro i j hi l jn eq
  by_cases t : j≤q
  · rw [e (by omega : i≤q),e t] at eq
    rw [e (by omega : i≤q)]
    rcases Nat.lt_or_ge j a with r|r
    · rw [Nat.min_eq_left (by omega : i≤a),Nat.min_eq_left (by omega : j≤a)] at eq
      rw [Nat.min_eq_left (by omega : i≤a)]
      exact s.room hi l (by omega) eq
    rw [Nat.min_eq_right r] at eq
    by_cases h : i<a
    · rw [Nat.min_eq_left (Nat.le_of_lt h)] at eq
      exact False.elim (Nat.ne_of_lt (before hi h) eq)
    rw [eq];omega
  rw [show joinColors p q (setBlock c' a (c' a)) c' j=c' (p+(j-q)) from if_neg t] at eq
  by_cases i0 : i≤q
  · rw [e i0] at eq
    exact False.elim (Nat.ne_of_lt (Nat.lt_of_le_of_lt (b hi i0) (after (by omega) (by omega))) eq)
  rw [joinColors,if_neg i0] at eq ⊢
  exact Nat.le_trans (by omega) (s.room (by omega) (by omega) (by omega) eq)

end BM.Table
