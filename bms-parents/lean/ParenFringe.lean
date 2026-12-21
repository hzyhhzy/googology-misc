import ParenCalm
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- The common suffix of a rewrite. Its only possible address in
the replacement is the root, which may have moved from b to a+1. -/
def Port (a b p q x y : Nat) : Prop :=
  (x=y ∧ x≤a) ∨ (x=b ∧ y=a+1 ∧ b≤p ∧ a<q) ∨ ∃ u, 0<u ∧ x=p+u ∧ y=q+u

theorem Port.coordinate (ab : a<b) (ap : a≤p) (aq : a≤q) :
    Coordinate p q (Port a b p q) := by
  refine ⟨.inl ⟨rfl,Nat.zero_le _⟩,fun _ v => .inr (.inr ⟨_,v,rfl,rfl⟩),?_⟩
  intro i j x y e u
  rcases e with h|h|⟨_,h⟩ <;> rcases u with v|v|⟨_,v⟩ <;> omega

theorem Port.fixed (hi : i≤a) : Port a b p q i i := .inl ⟨rfl,hi⟩

theorem Port.anchor (bp : b≤p) (aq : a<q) : Port a b p q b (a+1) :=
  .inr (.inl ⟨rfl,rfl,bp,aq⟩)

structure Fringe (P Q : Table h) (a b p q : Nat) : Prop
    extends Parallel P Q p q (Port a b p q) where
  ab : a<b
  ap : a≤p
  aq : a≤q
  mp : P.Marked
  mq : Q.Marked
  past : ∀ ⦃i⦄, i≤a → ∀ r, P.p i r=Q.p i r

theorem Slot.fringe (w : Slot P Q a h p a) (mp : P.Marked) :
    Fringe P Q a (a+1) p a := by
  refine ⟨⟨Port.coordinate (Nat.lt_succ_self _) w.left (Nat.le_refl _),w.le,w.ge,w.size,?_⟩,
    Nat.lt_succ_self _,w.left,Nat.le_refl _,mp,w.shortMark mp,fun _ g => common_initial w.common g⟩
  intro u r hu n hr
  rcases w.tail hu n r hr with ⟨e,h⟩|f
  · exact .inl ⟨e,h.le⟩
  exact .inr (.inr f)

theorem Hinge.fringe (w : Hinge P Q (a+1) s p q) (mp : P.Marked) (mq : Q.Marked) :
    Fringe P Q a (a+1) p q := by
  have l := w.left;have n := w.right
  refine ⟨⟨Port.coordinate (Nat.lt_succ_self _) (by omega) (by omega),w.le,w.ge,w.size,?_⟩,
    Nat.lt_succ_self _,by omega,by omega,mp,mq,fun _ g => w.past (Nat.lt_succ_of_le g)⟩
  intro u r hu n' hr
  rcases w.tail hu n' r hr with ⟨e,h⟩|f
  · rcases Nat.eq_or_lt_of_le h.le with d|d
    · exact .inr (.inl ⟨d,e.symm.trans d,l,n⟩)
    exact .inl ⟨e,Nat.le_of_lt_succ d⟩
  exact .inr (.inr f)

end BM.Table
