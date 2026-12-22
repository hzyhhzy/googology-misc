import HardyPulse

namespace SCG.Hardy
open scoped Classical
noncomputable section


def Tame (f : ℕ → ℕ) := ∃ k, ∀ n, f n ≤ pulse k (n+1)

namespace Tame
variable {f g h : ℕ → ℕ}

theorem var : Tame (fun n => n) :=
  ⟨0,fun _ => (Nat.le_succ _).trans (pulse.above ..).le⟩

theorem const (c : ℕ) : Tame (fun _ => c) := ⟨c,fun _ => pulse.le_at c (Nat.succ_pos _)⟩

theorem of_le (a : Tame f) (w : ∀ n, g n ≤ f n) : Tame g := by
  obtain ⟨k,v⟩ := a
  exact ⟨k,fun n => (w n).trans (v n)⟩

theorem both (a : Tame f) (b : Tame g) :
    ∃ k, (∀ n, f n ≤ pulse k (n+1)) ∧ ∀ n, g n ≤ pulse k (n+1) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact ⟨max i j,fun n => (u n).trans (pulse.height (le_max_left i j) _),
    fun n => (v n).trans (pulse.height (le_max_right i j) _)⟩

theorem comp (a : Tame f) (b : Tame g) : Tame (fun n => f (g n)) := by
  obtain ⟨k,u,v⟩ := both a b
  exact ⟨k+2,fun n => (u _).trans ((pulse.mono k (Nat.succ_le_succ (v n))).trans
    (pulse.combine k (Nat.succ_pos n)))⟩

theorem max (a : Tame f) (b : Tame g) : Tame (fun n => Max.max (f n) (g n)) := by
  obtain ⟨k,u,v⟩ := both a b
  exact ⟨k,fun n => max_le (u _) (v _)⟩

theorem add (a : Tame f) (b : Tame g) : Tame (fun n => f n+g n) := by
  obtain ⟨k,u,v⟩ := both a b
  refine ⟨k+2,fun n => le_trans ?_ (pulse.twice (k+1) (Nat.succ_pos n))⟩
  have d := pulse.height (show 1 ≤ k+1 by omega) (pulse (k+1) (n+1))
  rw [pulse.initial] at d
  have l := pulse.step k (n+1)
  have a' := u n
  have b' := v n
  dsimp only
  omega

theorem exp (a : Tame f) : Tame (fun n => 2^(f n)) :=
  comp (f := fun n => 2^n) ⟨2,fun n =>
    (pulse.exp le_rfl n).trans (pulse.mono 2 (Nat.le_succ n))⟩ a

theorem mul (a : Tame f) (b : Tame g) : Tame (fun n => f n*g n) := by
  refine (a.add b).exp.of_le fun n => ?_
  rw [Nat.pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le

theorem pow (a : Tame f) (b : Tame g) : Tame (fun n => f n ^ g n) := by
  refine (a.mul b).exp.of_le fun n => ?_
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem phase (k : ℕ) : Tame (fun n => pulse k (n+1)) := ⟨k,fun _ => le_rfl⟩

theorem scale (k : ℕ) : Tame (tower k) := by
  induction k with
  | zero => exact var
  | succ k ih => exact ih.exp

/-- An indexed recursion over any state type. The step bound is
uniform for all arguments and states lying below a common budget. -/
theorem recBound {X : Type} (load : X → ℕ) (start : ℕ → X)
    (next : ℕ → ℕ → X → X) (base : Tame (fun n => load (start n))) (steps : Tame f)
    (cost : Tame g) (step : ∀ n i x b, n ≤ b → i ≤ b → load x ≤ b → load (next n i x) ≤ g b) :
    Tame (fun n => load (Nat.rec (start n) (next n) (f n))) := by
  obtain ⟨k,w⟩ := cost
  have gain : Tame (pulse (k+2)) := (phase _).of_le (fun n => pulse.mono _ (Nat.le_succ n))
  refine (gain.comp ((var.max base).max steps)).of_le fun n => ?_
  let v := Max.max (Max.max n (load (start n))) (f n)
  let r := pulse (k+1)
  let q (i : ℕ) : X := Nat.rec (start n) (next n) i
  have bound : ∀ i ≤ f n, load (q i) ≤ repeatFrom r i (v+1) := by
    intro i
    induction i with
    | zero =>
      intro _
      change load (start n) ≤ v+1
      unfold v
      omega
    | succ i ih =>
      intro t
      let b := repeatFrom r i (v+1)
      have h : v+1 ≤ b := repeatFrom.up (pulse.above _) _ _
      have vb : n ≤ b ∧ i ≤ b ∧ 0 < b := by unfold v at *;omega
      have c := step n i (q i) b vb.1 vb.2.1 (ih (by omega))
      rw [repeatFrom.last]
      exact c.trans ((w _).trans (pulse.next k vb.2.2))
  change load (q (f n)) ≤ repeatFrom r (v+1) v
  have w : v+1 ≤ r v := pulse.above ..
  exact (bound _ le_rfl).trans ((repeatFrom.grow (pulse.mono _) w _).trans
    (repeatFrom.long (pulse.above _) (show f n ≤ v by unfold v;omega) _))

end Tame

theorem Elementary.tame {f : ℕ → ℕ} (h : Elementary f) : Tame f := by
  obtain ⟨k,v⟩ := h
  exact (Tame.scale k).of_le v

#print axioms Tame.recBound
#print axioms Elementary.tame

end
end SCG.Hardy
