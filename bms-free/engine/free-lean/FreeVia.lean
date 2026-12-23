import FreeReach
/-! Follow only the highest present parent in each column. A low cut
cannot be the reason for postponing an earlier obligation. -/
namespace BM.Table.Free.Deferred
set_option autoImplicit false
variable {h x y z i j : Nat} {P Q : Table h}

/-- Includes a path of length zero, used for an immediate low edge. -/
inductive Via (P : Table h) : Nat → Nat → Prop
  | refl (i : Nat) : Via P i i
  | step {i j : Nat} : 1 < P.control i → Via P (P.p i (P.control i)) j → Via P i j

namespace Via

theorem le (a : Via P j i) : i ≤ j := by
  induction a with
  | refl => exact Nat.le_refl _
  | step _ _ ih => exact Nat.le_trans ih (P.le _ _)

theorem next (a : Via P j i) (lt : i < j) :
    1 < P.control j ∧ Via P (P.p j (P.control j)) i := by
  cases a with
  | refl => omega
  | step h b => exact ⟨h,b⟩

theorem last (a : Via P P.n i) (lt : i < P.n) :
    1 < P.top ∧ Via P P.root i := by
  have b := a.next lt
  have c : P.Live := Nat.lt_trans (by decide : 0 < 1) b.1
  rw [c.root_eq]
  exact b

theorem same (a : Via P j i) (s : ∀ x, i < x → x ≤ j → ∀ r, Q.p x r = P.p x r) :
    Via Q j i := by
  induction a with
  | refl => exact .refl _
  | @step x y c b ih =>
    have hx := P.lt_of_ne (P.at_control (Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 1) c)))
    have ly := b.le
    have e := s x (by omega) (Nat.le_refl _)
    have r := control_eq e
    apply Via.step
    · rw [r]; exact c
    rw [r,e]
    exact ih fun t lt le => s t lt (by omega)

theorem turn (a : Via P j i) (l : P.Live) (hi : P.root ≤ i) (hj : j ≤ P.n) :
    Via P.turn (j+P.w) (i+P.w) := by
  induction a with
  | refl => exact .refl _
  | @step x y c b ih =>
    have hx := P.lt_of_ne (P.at_control (Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 1) c)))
    have ly := b.le
    have big : P.root < x := by omega
    have ep : P.turn.p (x+P.w) (P.control x) = P.p x (P.control x) + P.w := by
      rw [l.turn_copy big hj,move_ge (Nat.le_trans hi ly)]
    have r : P.turn.control (x+P.w) = P.control x := by
      apply P.turn.control_unique
      · right; rw [ep]; have := l.wpos; omega
      intro t gt
      rw [l.turn_copy big hj,P.above_control gt,move_lt l.pos]
    apply Via.step
    · rw [r]; exact c
    rw [r,ep]
    exact ih hi (by omega)
end Via
end BM.Table.Free.Deferred
