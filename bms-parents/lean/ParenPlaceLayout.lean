import ParenJoinLayout
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

variable {L M : Nat → Nat → Prop}

/-- Positions assigned to the new prefix form a subsequence of
the discarded prefix. -/
structure PrefixPlaces (p q : Nat) (F : Nat → Nat) : Prop where
  within : ∀ ⦃i⦄, 0<i → i≤q → 0<F i ∧ F i≤p
  spread : ∀ ⦃i j⦄, 0<i → i≤j → j≤q → F i+j≤F j+i

theorem PrefixPlaces.still (h : q≤p) : PrefixPlaces p q id :=
  ⟨fun _ l n => ⟨l,Nat.le_trans n h⟩,fun _ _ _ _ _ => Nat.le_of_eq (Nat.add_comm _ _)⟩

theorem PrefixPlaces.rest (z : PrefixPlaces p q F) (hi : 0<i) (l : i≤q) :
    F i+q≤p+i :=
  Nat.le_trans (z.spread hi l (Nat.le_refl _)) (Nat.add_le_add_right
    (z.within (Nat.lt_of_lt_of_le hi l) (Nat.le_refl _)).2 _)

theorem PrefixPlaces.all (z : PrefixPlaces p q F) (w : Parallel P Q p q L) :
    Places P Q (joinColors p q F id) := by
  have len := w.size
  have np := w.le
  constructor
  · intro i hi n
    rw [joinColors]
    split
    · rename_i l
      exact ⟨(z.within hi l).1,Nat.le_trans (z.within hi l).2 np⟩
    simp only [id];omega
  intro i j hi l n
  simp only [joinColors,id]
  split
  · rename_i h
    have := z.rest hi h
    split
    · exact z.spread hi l (by assumption)
    omega
  rw [if_neg (by omega : ¬j≤q)];omega

theorem Parallel.reuse (w : Parallel P Q p q L) (old : MarkedState P f c' N)
    (mq : Q.Marked) (cut : ClearAt f p) (new : Layout Q q g H)
    (v : PrefixPlaces p q F) (col : ∀ ⦃i⦄, 0<i → i≤q → H i=c' (F i)) :
    InBounds Q N := by
  have z := old.palette.toSeats.subseq (v.all w)
  have eq ⦃i⦄ (hi : 0<i) : joinColors p q H c' i = (c' ∘ joinColors p q F id) i := by
    simp only [Function.comp_apply,joinColors,id]
    split
    · exact col hi (by assumption)
    rfl
  apply w.joinLayout old mq cut new
  · intro i hi n
    exact ⟨F i,(v.within hi n).1,(v.within hi n).2,(col hi n).symm⟩
  refine ⟨?_,?_,?_⟩
  · intro i h n
    rw [eq h];exact z.range h n
  · intro i j h l n
    rw [eq h,eq (by omega : 0<j)];exact z.mono h l n
  intro i j h l n
  rw [eq h,eq (by omega : 0<j)];exact z.room h l n

end BM.Table
