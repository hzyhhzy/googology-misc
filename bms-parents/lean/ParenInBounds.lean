import ParenSeats
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

def InBounds (P : Table h) (N : Nat) := ∃ f c, MarkedState P f c N

theorem InBounds.width (v : InBounds P N) : P.n≤2^(N-1) := by
  obtain ⟨_,_,b⟩ := v;exact b.palette.bound

theorem capacity.pos (N k : Nat) : 0<capacity N k := Nat.pow_pos (by omega)

theorem Palette.initial (P : Table h) : Palette P id id P.n := by
  refine ⟨⟨fun _ l r => ⟨l,r⟩,fun _ _ _ h _ => h,?_⟩,?_,?_⟩
  · intro i j hi _ _ eq
    change i=j at eq
    rw [←eq,Nat.add_sub_cancel_left];exact capacity.pos _ _
  · intro i j _ lt _ e;exact False.elim (Nat.not_le_of_lt lt e)
  intro i j _ lt _ _ eq;exact False.elim (Nat.ne_of_lt lt eq)

theorem Marked.seed_state [Rank h] (mp : P.Marked) : InBounds P.seed P.seed.n :=
  ⟨id,id,mp.seed_spec.1,mp.seed_spec.2.2.2.tended,.initial _⟩

theorem InBounds.build (mp : P.Marked) (houses : ∀ ⦃i⦄, 0<i → i≤P.n → Housed P f i)
    (palette : Palette P f c' N) : InBounds P N := by
  refine ⟨_,c',mp,Tended.cover mp houses,⟨palette.toSeats,?_,?_⟩⟩
  · intro i j hi lt n g
    rw [limitF,if_pos (by omega : i≤P.n)] at g
    exact palette.block hi lt n g
  intro i j hi lt n g
  rw [limitF,if_pos (by omega : i≤P.n)] at g
  exact palette.aux hi lt n g

/-- Subsequence positions. -/
structure Places (P Q : Table h) (F : Nat → Nat) : Prop where
  within : ∀ ⦃i⦄, 0<i → i≤Q.n → 0<F i ∧ F i≤P.n
  spread : ∀ ⦃i j⦄, 0<i → i≤j → j≤Q.n → F i+j≤F j+i

theorem Places.lt (v : Places P Q F) (hi : 0<i) (l : i<j) (n : j≤Q.n) : F i<F j := by
  have := v.spread hi (Nat.le_of_lt l) n;omega

theorem Seats.subseq (z : Seats P c' N) (w : Places P Q F) : Seats Q (c' ∘ F) N := by
  refine ⟨fun _ hi n => z.range (w.within hi n).1 (w.within hi n).2,?_,?_⟩
  · intro i j hi l n
    have := w.spread hi l n
    exact z.mono (w.within hi (by omega : i≤Q.n)).1 (by omega) (w.within (by omega) n).2
  intro i j hi l n e
  have t := w.spread hi l n
  have d := z.room (w.within hi (by omega : i≤Q.n)).1 (by omega) (w.within (by omega) n).2 e
  exact Nat.le_trans (by omega) d

theorem Palette.apart (z : Palette P f c' N) (hi : 0<i) (l : i<j) (n : j≤P.n)
    (g : f i<j) (bad : ¬Auxiliary P j) : c' i<c' j :=
  Nat.lt_of_le_of_ne (z.mono hi (Nat.le_of_lt l) n) fun eq => bad (z.aux hi l n g eq)

end BM.Table
