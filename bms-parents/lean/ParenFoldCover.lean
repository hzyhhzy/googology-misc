import ParenReceipt
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Live.coilOne (l : Q.Live) : (Q.coil 1).n=Q.n+Q.w := by
  rw [l.coil_n,Nat.one_mul]

theorem Live.coilPrior (l : Q.Live) (hi : i<Q.n+Q.w) (r : Nat) :
    (Q.coil 1).p i r=Q.turn.p i r := by
  have b := l.coil_old (by rw [l.coilOne];exact hi : i<(Q.coil 1).n) r
  rw [l.expand,drop_p (by rw [l.pump_n,Nat.one_mul];exact hi : i<(Q.pump 1).n)] at b
  exact b

theorem Live.coilLow (l : Q.Live) (mq : Q.Marked)
    (hi : Safe Q.root (Q.top-1) r i) :
    Chain (Q.coil 1) r (move Q.root Q.w i) i := by
  rcases hi with lt|⟨rfl,c⟩
  · rw [move_lt lt];exact .refl _
  rw [move_self]
  have e := (l.slide mq).low (by have := l.pos;have : 0<Q.top := l;omega : r<Q.top)
  exact e.same (fun _ _ h => l.coilPrior (by have := l.lt;omega) _)

theorem Fold.cover (w : Fold P Q.root Q.top q p f) (slot : Slot P Q q h p q)
    (qn : q<Q.n) (l : Q.Live) (mq : Q.Marked) :
    ∃ F, Emb (P.take p) (Q.coil 1) F ∧ (∀ i, i≤q → F i=i) ∧ F p≤q+Q.w := by
  let F := fun i => if i≤q then i else f i+Q.w
  have old : ∀ ⦃i⦄, i≤q → F i=i := fun _ hi => if_pos hi
  have new : ∀ ⦃i⦄, q<i → i≤p → F i=move Q.root Q.w (f i) := by
    intro i hi hp;unfold F;rw [if_neg (by omega),move_ge (w.start hi hp)]
  have aq := w.left
  have qp := w.right
  have pp := w.bound
  have s0 := l.root_w
  have pn : (P.take p).n=p := Nat.min_eq_left pp
  have mx : F p≤q+Q.w := by
    by_cases e : p≤q
    · rw [old e];omega
    rw [new (by omega) (Nat.le_refl _),move_ge (w.start (by omega) (Nat.le_refl _))]
    exact Nat.add_le_add_right (w.stop (by omega) (Nat.le_refl _)) _
  have push : ∀ ⦃i j r⦄, i≤q → Chain P r i j →
      Chain (Q.coil 1) r (move Q.root Q.w i) (move Q.root Q.w j) := by
    intro i j r hi path
    have c : Chain Q r i j := path.same fun _ _ u => (common_initial slot.common (by omega) _).symm
    have y := (l.slide mq).emb.path (by omega : i≤Q.n) c
    exact y.same (fun _ _ h => l.coilPrior (by have := move_high Q.root Q.w i;omega) _)
  refine ⟨F,⟨old (by omega),by rw [pn,l.coilOne];omega,?_,?_⟩,fun _ e => old e,mx⟩
  · intro i j ij jp
    rw [pn] at jp
    by_cases e : j≤q
    · rw [old e,old (by omega : i≤q)];exact ij
    have qj : q<j := by omega
    rw [new qj jp,move_ge (w.start qj jp)]
    by_cases e : i≤q
    · rw [old e];have := w.start qj jp;omega
    rw [new (by omega : q<i) (by omega),move_ge (w.start (by omega : q<i) (by omega))]
    exact Nat.add_lt_add_right (w.mono (by omega) ij jp) _
  intro i hi r hr
  rw [pn] at hi
  rw [P.take_p hi]
  by_cases e : i≤q
  · rw [old e,old (Nat.le_trans (P.le _ _) e),common_initial slot.common e,
      ←turn_old (by omega : i<Q.n),←l.coilPrior (by omega : i<Q.n+Q.w)]
    exact .one _ _ _
  have b : q<i := by omega
  rw [new b hi]
  rcases w.edge b hi hr with ⟨s,c⟩|⟨s,c⟩
  · rw [old (Nat.le_trans s.le aq)]
    exact (push (w.stop b hi) c).trans (l.coilLow mq s)
  rw [new s (Nat.le_trans (P.le _ _) hi)]
  exact push (w.stop b hi) c

end BM.Table
