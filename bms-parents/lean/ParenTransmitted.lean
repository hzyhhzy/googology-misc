import ParenProjectTip
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- Once a projected edge is positive and lies before the
anchor, the entire suffix of that column is copied literally. -/
def Transmitted (Z U : Table h) (a s : Nat) :=
  ∀ ⦃r⦄, 0<r → 0<U.p U.n r → U.p U.n r<a → (U.n=a → s≤r) →
    ∀ ⦃j⦄, r≤j → U.p U.n j=Z.p Z.n j

theorem Slide.transmit (w : Slide U Z a d s) (m : U.Marked) : Transmitted Z U a s := by
  intro r _ _ lt lo j h
  have l := Nat.lt_of_le_of_lt (m.row_le (Nat.le_refl _) h) lt
  rw [w.len,w.row w.le (Nat.le_refl _) (fun e => Nat.le_trans (lo e) h),move_lt l]

theorem Deck.transmit (w : Deck Z a v s) : Transmitted Z (Z.project a v) a s := by
  intro r hr hp l _ j h
  have e := Z.project_last w.pos w.av w.endV hr
  have src : Z.p Z.n r<a := by
    rw [e] at hp l
    split at hp <;> rename_i t
    · omega
    rw [if_neg t] at l
    unfold sink at l
    split at l <;> omega
  have clear : Z.cutAt a v=0 := by
    by_cases g : 0<Z.cutAt a v
    · have u : r≤Z.cutAt a v := Nat.le_of_not_gt fun t => Nat.ne_of_gt hp (w.zeroed g t)
      have := (cutAt_hit g).1
      have := w.ordinary.marked.row_le (Nat.le_refl _) u
      omega
    omega
  rw [Z.project_clear w.pos w.av w.endV clear (by omega : 0<j),
    sink_lt (Nat.lt_of_le_of_lt (w.ordinary.marked.row_le (Nat.le_refl _) h) src)]

theorem Stage.transmit (w : Stage Z C G d) : Transmitted Z (Z.quotient G d) G.root G.top := by
  rcases Nat.eq_or_lt_of_le w.left with e|e
  · exact (w.front e.symm).symm ▸ (w.head_slide e.symm).transmit (w.head_ready e.symm).ordinary.marked
  rw [w.body e];exact (w.deck e).transmit

theorem Pilot.transmit (w : Pilot Z C G d) : Transmitted Z (Z.quotient G d) G.root G.top := by
  rcases w.mode with ⟨g,_⟩|⟨_,u⟩
  · exact g.transmit
  exact u.slide.transmit w.view.fresh

end BM.Table
