import ParenPlaceLayout
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

def cropped (f : Nat → Nat) (a i : Nat) := min (f i) a

theorem Fringe.crop (w : Fringe P Q a b p q) (old : MarkedState P f c' N)
    (v : Provenance P Q a q)
    (keep : ∀ ⦃i⦄, 0<i → i≤a → Start f i → Bed P i (f i) → Bed Q i (min (f i) a)) :
    Layout Q a (cropped f a) c' := by
  have n := Nat.le_trans w.ap w.le
  refine ⟨?_,fun _ _ _ => Nat.min_le_right _ _,?_,?_⟩
  · intro j hj ja
    obtain ⟨i,l,r,s,g⟩ := old.tended.locate hj (by omega)
    have z := keep g.pos (by omega) s g
    refine ⟨i,_,l,by omega,z,?_⟩
    intro k h t
    rw [cropped,old.tended.uniform g.pos (by omega) h (by omega)]
  · intro i j hi l m h
    exact old.palette.block hi l (by omega) (Nat.le_trans h (Nat.min_le_left _ _))
  intro i j hi l m h e
  unfold cropped at h
  exact w.earlyAux v (by omega) m (old.palette.aux hi l (by omega) (by omega) e)

theorem Slot.delete_layout (w : Slot P Q a h p a) (old : MarkedState P f c' N)
    (o : (P.take a).Standard) (cut : ClearAt f p) : Layout Q a (cropped f a) c' := by
  have v : Provenance P Q a a :=
    ⟨fun _ l e => False.elim (by omega),fun _ _ l e => False.elim (by omega)⟩
  apply (w.fringe old.mark).crop old v
  intro i hi l _ z
  rcases Nat.lt_or_ge a (f i) with e|e
  · rw [Nat.min_eq_right (Nat.le_of_lt e)]
    exact w.shortenBed old.mark o l e (cut hi (Nat.le_trans l w.left)) z
  rw [Nat.min_eq_left e]
  exact w.earlierBed old.mark o.ordinary e z

theorem Slot.delete_state (w : Slot P Q a h p a) (old : MarkedState P f c' N)
    (o : (P.take a).Standard) (cut : ClearAt f p) : InBounds Q N :=
  w.hinge.parallel.reuse old (w.shortMark old.mark) cut (w.delete_layout old o cut)
    (PrefixPlaces.still w.left) (fun _ _ _ => rfl)

end BM.Table
