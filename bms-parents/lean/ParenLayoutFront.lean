import ParenProjectBed
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

theorem Layout.unchanged (old : MarkedState P f c' N) (n : a≤P.n) (clear : ClearAt f a)
    (beds : ∀ ⦃i⦄, 0<i → i≤a → Start f i → Bed P i (f i) → Bed Q i (f i))
    (aux : ∀ ⦃i⦄, 0<i → i≤a → Auxiliary P i → Auxiliary Q i) :
    Layout Q a f c' := by
  refine ⟨?_,clear,?_⟩
  · intro j hi m
    obtain ⟨i,l,t,z,b⟩ := old.tended.locate hi (Nat.le_trans m n)
    exact ⟨i,f i,l,t,beds b.pos (by omega) z b,old.tended.uniform b.pos (by omega)⟩
  intro i j h l m g eq
  exact aux (by omega) m (old.palette.aux h l (by omega) g eq)

def setBlock (f : Nat → Nat) (i t j : Nat) := if j<i then f j else t

theorem Layout.widen (w : Layout Q (i-1) g H) (b : Bed Q i q)
    (same : ∀ ⦃j⦄, 0<j → j<i → F j=H j)
    (strict : ∀ ⦃j k⦄, 0<j → j<i → i≤k → k≤q → H j<F k) :
    Layout Q q (setBlock g i q) F := by
  have hi := b.pos;have n := b.base
  refine ⟨?_,?_,?_⟩
  · intro j hj jq
    rcases Nat.lt_or_ge j i with l|l
    · exact (w.house hj (by omega)).map (w.closed hj (by omega : j≤i-1))
        (fun _ _ m => if_pos (by omega))
    exact ⟨i,q,l,jq,b,fun _ k _ => if_neg (Nat.not_lt_of_ge k)⟩
  · intro j hj jq
    rw [setBlock];split
    · have := w.closed hj (by omega : j≤i-1);omega
    exact Nat.le_refl _
  intro j k hj jk kq e eq
  by_cases l : j<i
  · rw [setBlock,if_pos l] at e
    rw [same hj l] at eq
    by_cases h : k<i
    · rw [same (by omega) h] at eq
      exact w.aux hj jk (by omega) e eq
    exact False.elim (Nat.ne_of_lt (strict hj l (by omega) kq) eq)
  rw [setBlock,if_neg l] at e;omega

theorem Layout.append (w : Layout Q (i-1) g H) (b : Bed Q i q)
    (strict : ∀ ⦃j⦄, 0<j → j<i → H j<c) :
    Layout Q q (setBlock g i q) (setBlock H i c) :=
  w.widen b (fun _ _ e => if_pos e) (fun _ _ h l g _ => by
    rw [setBlock,if_neg (Nat.not_lt_of_ge g)];exact strict h l)

theorem Bed.used (b : Bed P i t) (l : i<t) : ¬Auxiliary P i := by
  intro z
  have e := b.line (by omega : i<i+1) l
  have := P.lt (by omega : 0<i+1) 1
  exact z.unused (by omega : i<i+1) (Nat.le_trans l b.le) (by omega : 0<1) (by omega)

theorem Palette.start (w : Palette P f c' N) (hi : 0<i) (n : i≤P.n)
    (z : Start f i) (use : ¬Auxiliary P i) (hj : 0<j) (ji : j<i) : c' j<c' i :=
  w.apart hj ji n (Nat.lt_of_le_of_lt (z hj (by omega)) (by omega)) use

end BM.Table
