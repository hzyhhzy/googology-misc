import BMCover
/-!
A single low control at q can expose any low parent strictly below q
of a column w in the copied interval. The bound z is inclusive.
-/
namespace BM.Table.Free.Deferred
set_option autoImplicit false
variable {h x y z t v i j : Nat} {P Q : Table h}

inductive Reach (P : Table h) (z : Nat) : Nat → Nat → Prop
  | refl (x : Nat) : Reach P z x x
  | zero (x : Nat) : Reach P z x 0
  | step {x y w : Nat} : x ≤ w → w ≤ z → P.p w 1 < x →
      Reach P z (P.p w 1) y → Reach P z x y

theorem move_weak {u d : Nat} (a : x ≤ y) : move u d x ≤ move u d y := by
  rcases Nat.eq_or_lt_of_le a with rfl|l
  · exact Nat.le_refl _
  exact Nat.le_of_lt (move_mono l)

namespace Reach

theorem le (a : Reach P z x y) : y ≤ x := by
  induction a with
  | refl | zero => omega
  | step _ _ _ _ ih => omega

theorem trans (a : Reach P z x y) (b : Reach P z y t) : Reach P z x t := by
  induction a with
  | refl => exact b
  | zero =>
    rw [show t = 0 from Nat.eq_zero_of_le_zero b.le]
    exact .zero _
  | step xe ez l _ ih => exact .step xe ez l (ih b)

theorem between (a : Reach P z x y) (lo : y ≤ t) (hi : t ≤ x) : Reach P z t y := by
  induction a with
  | refl => rw [Nat.le_antisymm hi lo]; exact .refl _
  | zero => exact .zero _
  | @step x y w xe ez lt a ih =>
    by_cases e : t ≤ P.p w 1
    · exact ih lo e
    exact .step (w:=w) (by omega) (by omega) (by omega) a

theorem weak (a : Reach P z x y) (hz : z ≤ v) : Reach P v x y := by
  induction a with
  | refl => exact .refl _
  | zero => exact .zero _
  | step xe ez l _ ih => exact .step xe (Nat.le_trans ez hz) l ih

theorem same (a : Reach P z x y) (eq : ∀ w, w ≤ z → Q.p w 1 = P.p w 1) :
    Reach Q z x y := by
  induction a with
  | refl => exact .refl _
  | zero => exact .zero _
  | @step x y w xe ez l _ ih =>
    exact .step xe ez (by rw [eq w ez]; exact l) (by rw [eq w ez]; exact ih)

theorem old (a : Reach P z x y) (hz : z < P.n) : Reach P.turn z x y :=
  a.same fun _ le => turn_old (Nat.lt_of_le_of_lt le hz) 1

theorem one (P : Table h) (hi : i ≤ z) : Reach P z i (P.p i 1) := by
  by_cases e : i = 0
  · rw [e,P.zero]; exact .refl _
  exact .step (Nat.le_refl _) hi (P.lt (by omega) _) (.refl _)

theorem next (a : Reach P x x y) (ne : x ≠ y) : Reach P x (P.p x 1) y := by
  cases a with
  | refl => contradiction
  | zero => exact .zero _
  | step h₁ h₂ _ c =>
    rw [Nat.le_antisymm h₂ h₁] at c
    exact c

theorem shrink (a : Reach P z x y) (le : x ≤ P.p z 1) : Reach P (z-1) x y := by
  induction a with
  | refl => exact .refl _
  | zero => exact .zero _
  | @step x y w xe ez l _ ih =>
    have : w ≠ z := by rintro rfl; omega
    exact .step xe (by omega) l (ih (by omega))

theorem before (a : Reach P x x y) (ne : x ≠ y) : Reach P (x-1) (P.p x 1) y :=
  (a.next ne).shrink (Nat.le_refl _)

theorem through (a : Reach P x x y) (ht : t < x) (hl : y ≤ t) :
    Reach P (x-1) t y ∨ t > P.p x 1 := by
  by_cases h : t ≤ P.p x 1
  · exact .inl ((a.before (by omega)).between hl h)
  exact .inr (by omega)

theorem from_chain (a : Chain P 1 x y) (le : x ≤ z) : Reach P z x y := by
  induction a with
  | refl => exact .refl _
  | step _ ih => exact (one P le).trans (ih (Nat.le_trans (P.le _ _) le))

theorem map (a : Reach P z x y) (g : Nat → Nat) (gz : g 0 = 0)
    (gm : ∀ {i j}, i ≤ j → g i ≤ g j)
    (s : ∀ w, w ≤ z → Reach Q v (g w) (g (P.p w 1))) :
    Reach Q v (g x) (g y) := by
  induction a with
  | refl => exact .refl _
  | zero => rw [gz]; exact .zero _
  | @step x y w xe ez l _ ih =>
    exact ((s w ez).between (gm (Nat.le_of_lt l)) (gm xe)).trans ih

theorem turn_move (a : Reach P z x y) (hz : z ≤ P.n) (l : P.Live)
    (back : 1 < P.top → Reach P P.n (P.p P.n 1) P.root) :
    Reach P.turn (move P.root P.w z) (move P.root P.w x) (move P.root P.w y) := by
  apply a.map _ (move_lt l.pos _) (fun h => move_weak h)
  intro w hw
  have hw' := move_weak (u:=P.root) (d:=P.w) hw
  rcases Nat.lt_trichotomy w P.root with lt|eq|gt
  · rw [move_lt lt,move_lt (Nat.lt_of_le_of_lt (P.le _ _) lt)]
    exact (one P (Nat.le_refl _)).old (Nat.lt_trans lt l.lt) |>.weak
      (Nat.le_trans hw (move_low _ _ _))
  · subst w
    rw [move_self,l.root_w] at hw' ⊢
    rw [move_lt (P.lt l.pos _)]
    apply Reach.weak _ hw'
    have front := one P.turn (Nat.le_refl P.n)
    rw [l.turn_seam,seam] at front
    split at front
    · rename_i hr
      have e : ∀ i, i ≤ P.n → P.turn.p i 1 = P.p i 1 := by
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl|lt
        · rw [l.turn_seam,seam,if_pos hr]
        exact turn_old lt 1
      exact (front.trans ((back hr).same e)).trans ((one P (Nat.le_of_lt l.lt)).same e)
    exact front
  · have d := one P.turn hw'
    rw [move_ge (Nat.le_of_lt gt), l.turn_copy gt (Nat.le_trans hw hz)] at d
    rw [move_ge (Nat.le_of_lt gt)]
    exact d

end Reach
end BM.Table.Free.Deferred
