import ParenTrunkStore
/-!
Expanding a detached continuation cannot introduce an old
external address in the protected interval. Any new edge
reading an address at or beyond the cut is internal.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Trunk.detached (w : Trunk X n u m) : Detached X u m (n-1) := by
  have := w.lt
  exact ⟨by omega,Nat.le_trans (Nat.sub_le _ _) w.start,
    fun _ _ l hi hr b => w.only (by omega) hi hr (by omega)⟩

namespace Detached

theorem turn (w : Detached P a s p) (l : P.Live) (hp : p<P.n) :
    Detached P.turn a s p := by
  have b := w.base
  have k := l.root_w
  refine ⟨b,by rw [turn_n];omega,?_⟩
  intro i r pi ni hr sm
  rcases Nat.lt_trichotomy i P.n with g|e|e
  · rw [turn_old g] at sm ⊢;exact w.safe pi (Nat.le_of_lt g) hr sm
  · subst i;rw [l.turn_seam,seam] at sm ⊢
    split
    · rename_i c;rw [if_pos c] at sm;exact w.safe hp (Nat.le_refl _) hr sm
    rename_i c;rw [if_neg c] at sm
    by_cases f : p<P.root
    · exact w.safe f (Nat.le_of_lt l.lt) hr sm
    have cap : Safe a s P.top P.root := by
      rw [l.root_eq];exact w.safe hp (Nat.le_refl _) l (by rw [←l.root_eq];omega)
    exact .inl (Nat.lt_of_lt_of_le (P.lt l.pos _) cap.le)
  rw [turn_n] at ni
  obtain ⟨x,g,h,rfl⟩ : ∃ x, P.root<x ∧ x≤P.n ∧ i=x+P.w :=
    ⟨i-P.w,by omega,by omega,by omega⟩
  rw [l.turn_copy g h] at sm ⊢
  rcases Nat.lt_or_ge (P.p x r) P.root with gt|ge
  · rw [move_lt gt] at sm ⊢
    by_cases f : p<x
    · exact w.safe f h hr sm
    have cap : Safe a s P.top P.root := by
      rw [l.root_eq];exact w.safe hp (Nat.le_refl _) l (by rw [←l.root_eq];omega)
    exact .inl (Nat.lt_of_lt_of_le gt cap.le)
  rw [move_ge ge] at sm;omega

theorem expand (w : Detached P a s p) (hp : p<P.n) (k : Nat) :
    Detached (P.expand k) a s p := by
  induction k generalizing P with
  | zero =>
    rw [expand_zero]
    refine ⟨w.base,by rw [drop_n];omega,?_⟩
    intro x r hx hu hr
    rw [drop_n] at hu
    rw [P.drop_p (by omega : x<P.n)]
    exact w.safe hx (by omega) hr
  | succ k ih =>
    by_cases l : P.Live
    · rw [←l.after_turn]
      exact ih (w.turn l hp) (by rw [turn_n];omega)
    rw [inert l]
    exact ⟨w.base,by rw [drop_n];omega,fun _ _ hx hu hr => by
      rw [drop_n] at hu
      rw [P.drop_p (by omega)]
      exact w.safe hx (by omega) hr⟩

end Detached

theorem Live.shiftTerm (l : P.Live) (mp : P.Marked) (k : Nat) :
    Slide (P.expand k) (P.expand (k+1)) P.root P.w P.top := by
  have e := (l.slide mp).expand l (Nat.le_refl _) (fun _ => Nat.le_refl _) k
  rw [l.after_turn] at e
  exact e

end BM.Table
