import FreeDeferredRank
import BMForest
/-! Greedy recognition of the low reachability relation and a finite
decision procedure for the delayed comparison, for a supplied map. -/
namespace BM.Table.Free.Deferred
set_option autoImplicit false
variable {h i j x y z w n : Nat} {A B P : Table h} {f : Nat → Nat}

/-- Right endpoint of the interval that can reach y with witnesses up to z. -/
def front (P : Table h) (y : Nat) : Nat → Nat
  | 0 => y
  | z+1 =>
    let t := front P y z
    if y ≤ P.p (z+1) 1 ∧ P.p (z+1) 1 ≤ t then max t (z+1) else t

theorem front_min (P : Table h) (y z : Nat) : y ≤ front P y z := by
  induction z with
  | zero => exact Nat.le_refl _
  | succ z ih =>
    rw [front]; split <;> omega

theorem front_closed (b : w ≤ z) (lo : y ≤ P.p w 1) (hi : P.p w 1 ≤ front P y z) :
    w ≤ front P y z := by
  induction z with
  | zero => omega
  | succ z ih =>
    rw [front] at hi ⊢
    split
    · omega
    · rename_i ne
      rw [if_neg ne] at hi
      rcases Nat.eq_or_lt_of_le b with rfl|lt
      · exact False.elim (ne ⟨lo,hi⟩)
      exact ih (by omega) hi

theorem front_sound (lo : y ≤ x) (hi : x ≤ front P y z) : Reach P z x y := by
  induction z generalizing x with
  | zero =>
    rw [front] at hi
    rw [Nat.le_antisymm hi lo]; exact .refl _
  | succ z ih =>
    by_cases le : x ≤ front P y z
    · exact (ih lo le).weak (Nat.le_succ _)
    rw [front] at hi
    split at hi
    · rename_i e
      exact .step (w:=z+1) (by omega) (Nat.le_refl _) (by omega)
        ((ih e.1 e.2).weak (Nat.le_succ _))
    omega

theorem front_zero (P : Table h) (z : Nat) : z ≤ front P 0 z := by
  induction z with
  | zero => omega
  | succ z ih =>
    apply front_closed (Nat.le_refl _) (Nat.zero_le _)
    rw [front]
    have := P.lt (by omega : 0 < z+1) 1
    split <;> omega

theorem front_complete (c : Reach P z x y) (le : x ≤ z) : x ≤ front P y z := by
  induction c with
  | refl => exact front_min _ _ _
  | zero => exact Nat.le_trans le (front_zero _ _)
  | step xw wz lt d ih =>
    exact Nat.le_trans xw (front_closed wz d.le (ih (by omega)))

def via (P : Table h) (i : Nat) : Nat → Nat → Bool
  | 0, j => j == i
  | k+1, j => j == i || (decide (1 < P.control j) && via P i k (P.p j (P.control j)))

theorem via_sound (a : via P i n j = true) : Via P j i := by
  induction n generalizing j with
  | zero =>
    simp [via] at a
    rw [a]; exact .refl _
  | succ k ih =>
    simp [via] at a
    rcases a with rfl|⟨l,b⟩
    · exact .refl _
    exact .step l (ih b)

theorem via_complete (a : Via P j i) (le : j ≤ n) : via P i n j = true := by
  induction a generalizing n with
  | refl => cases n <;> simp [via]
  | @step x y c d ih =>
    have lt := P.lt_of_ne (P.at_control (Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 1) c)))
    cases n with
    | zero => omega
    | succ k =>
      have t := ih (show P.p x (P.control x) ≤ k by omega)
      simp [via,c,t]

def accepts (A B : Table h) (f : Nat → Nat) : Prop :=
  f 0 = 0 ∧ f A.n ≤ B.n ∧
    ∀ i ∈ List.range (A.n+1),
      (∀ j ∈ List.range i, f j < f i) ∧
      (∀ r ∈ List.range (h+1), 1 < r → Chain B r (f i) (f (A.p i r))) ∧
      ∃ j ∈ List.range (A.n+1), via A i j j = true ∧
        f (A.p i 1) ≤ f i ∧ f i ≤ front B (f (A.p i 1)) (f j)

set_option synthInstance.maxSize 4096 in
instance : Decidable (accepts A B f) := by unfold accepts; infer_instance

theorem accepts_iff : accepts A B f ↔ Maps A B f := by
  unfold accepts
  simp only [List.mem_range]
  constructor
  · rintro ⟨hz,hb,u⟩
    refine ⟨hz,hb,fun lt le => (u _ (by omega)).1 _ lt,?_,?_⟩
    · intro i hi r hr
      by_cases s : r ≤ h
      · exact (u i (by omega)).2.1 r (by omega) hr
      rw [A.above (by omega : h < r),hz]
      exact .zero _ _ _
    intro i hi
    obtain ⟨j,hj,v,l,d⟩ := (u i (by omega)).2.2
    exact ⟨j,by omega,via_sound v,front_sound l d⟩
  intro a
  refine ⟨a.zero,a.bound,?_⟩
  intro i hi
  have h₁ : i ≤ A.n := by omega
  obtain ⟨j,hj,v,c⟩ := a.low h₁
  exact ⟨fun _ lt => a.mono lt h₁,fun _ _ hr => a.high h₁ hr,
    j,by omega,via_complete v (Nat.le_refl _),c.le,front_complete c (a.weak v.le hj)⟩

end BM.Table.Free.Deferred

#print axioms BM.Table.Free.Deferred.accepts_iff
