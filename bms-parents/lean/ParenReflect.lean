import ParenLanding
/-!
Reflection through a copied interval, also when the original
table is only marked. In particular an exact projection can
be checked by looking at the copied table.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {f : Nat → Nat}

namespace Slide
theorem pull_path (w : Slide P Q a d s)
    (hx : x ≤ P.n) (c : Chain Q r (move a d x) (move a d y)) : Chain P r x y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have h := move_le_iff.mp c.le
    rcases Nat.eq_or_lt_of_le h with e|lt
    · rw [e];exact .refl _
    have e := c.next (Nat.ne_of_gt (move_mono lt))
    rcases Nat.lt_trichotomy x a with lo|eq|hi
    · rw [move_lt lo,move_lt (Nat.lt_trans lt lo)] at c
      exact c.same (fun _ _ hy => (w.old (.inl (Nat.lt_of_le_of_lt hy lo))).symm)
    · subst x
      have g : Chain Q r (P.p a r) y := by
        rw [move_self,move_lt lt] at e c
        rcases Nat.lt_or_ge r s with l|k
        · rw [←w.old (.inr ⟨rfl,l⟩)]
          exact (c.squeeze (w.low l) (Nat.le_of_lt lt)).next (Nat.ne_of_gt lt)
        rw [w.high k] at e;exact e
      exact .step (g.same (fun _ _ hy =>
        (w.old (.inl (Nat.lt_of_le_of_lt hy (P.lt w.pos _)))).symm))
    rw [move_ge (Nat.le_of_lt hi),w.copy hi hx] at e
    exact .step (ih _ (P.lt (by omega) _) (Nat.le_trans (P.le _ _) hx) e)

theorem source_mark (w : Slide P Q a d s) (mq : Q.Marked) : P.Marked := by
  intro i hi r
  rcases Nat.lt_trichotomy i a with lo|eq|gt
  · rw [←w.old (.inl lo),←w.old (.inl lo)]
    exact (mq i (by rw [w.len];omega) _).same
      fun _ _ hx => (w.old (.inl (Nat.lt_of_le_of_lt
        (Nat.le_trans hx (Q.le _ _)) lo))).symm
  · subst i
    have le : a+d ≤ Q.n := by rw [w.len];omega
    have l := w.pos
    have c : Chain Q r (P.p a r) (P.p a (r+1)) := by
      by_cases ge : s ≤ r
      · rw [←w.high ge,←w.high (by omega : s ≤ r+1)]
        exact mq _ le _
      rw [←w.old (.inr ⟨rfl,(by omega : r < s)⟩)]
      by_cases low : r+1 < s
      · rw [←w.old (.inr ⟨rfl,low⟩)];exact mq _ (by omega) _
      have c := mq.lower le (Chain.one Q (r+1) (a+d))
      rw [w.high (by omega : s ≤ r+1)] at c
      exact (c.squeeze (w.low (by omega)) (P.le _ _)).next (Nat.ne_of_gt (P.lt l _))
    exact c.same fun _ _ hx =>
      (w.old (.inl (Nat.lt_of_le_of_lt hx (P.lt l _)))).symm
  apply w.pull_path (Nat.le_trans (P.le _ _) hi)
  rw [←w.copy gt hi,←w.copy gt hi]
  exact mq _ (by rw [w.len];omega) _

theorem old_low (w : Slide P Q a d s) (h : Safe a (s-1) r i) (hs : 0 < s) :
    P.p i r = Q.p i r := by
  have := w.pos
  exact (w.old (by unfold Safe at h;omega)).symm

end Slide
end BM.Table
