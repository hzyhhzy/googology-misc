import ParenPoolState
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat}

/-- Trace of the deterministic repair loop, after the preparation pass. -/
inductive MarkedSteps : Table h → Table h → Nat → Prop
  | done (P : Table h) : MarkedSteps P P 0
  | step {P Q : Table h} {n : Nat} : ¬P.Standard →
      MarkedSteps P.markedStep Q n → MarkedSteps P Q (n+1)

theorem MarkedSteps.sound [R : Rank h] (e : MarkedSteps P Q n) (v : InBounds P N) :
    InBounds Q N ∧ P ≈ʳ Q ∧
      n + Q.budget (2^(N-1)) ≤ P.budget (2^(N-1)) := by
  induction e with
  | done => exact ⟨v,.refl _,by omega⟩
  | step bad _ ih =>
    obtain ⟨w,z⟩ := v.next bad
    obtain ⟨t,u,k⟩ := ih w
    have := z.up.budget w.width
    exact ⟨t,z.rank.trans u,by omega⟩

theorem InBounds.go (v : InBounds P N) (r : Nonempty (Rank h)) (bad : ¬P.standardB=true) :
    InBounds P.markedStep N ∧ P.markedStep.budget (2^(N-1)) < P.budget (2^(N-1)) := by
  obtain ⟨R⟩ := r
  obtain ⟨w,z⟩ := v.next (failB bad)
  exact ⟨w,z.up.budget w.width⟩

/-- Neither the width bound nor the endpoint and color witnesses are evaluated. -/
def markedLoop (r : Nonempty (Rank h)) (N : Nat) (P : Table h) (v : InBounds P N) : Table h :=
  if b : P.standardB=true then P
  else markedLoop r N P.markedStep (v.go r b).1
termination_by P.budget (2^(N-1))
decreasing_by exact (v.go r b).2

variable [R : Rank h]
include R in
theorem markedLoop_steps (r : Nonempty (Rank h)) (v : InBounds P N) :
    (markedLoop r N P v).Standard ∧ ∃ n, MarkedSteps P (markedLoop r N P v) n := by
  induction P, v using markedLoop.induct r N with
  | case1 P v b =>
    rw [markedLoop,dif_pos b];exact ⟨standardB_iff.mp b,0,.done _⟩
  | case2 P v b ih =>
    rw [markedLoop,dif_neg b]
    obtain ⟨s,n,d⟩ := ih
    exact ⟨s,n+1,.step (failB b) d⟩

theorem markedLoop_correct (r : Nonempty (Rank h)) (v : InBounds P N) :
    Normal P (markedLoop r N P v) ∧ (markedLoop r N P v).n≤2^(N-1) := by
  obtain ⟨s,_,d⟩ := markedLoop_steps r v
  obtain ⟨z,u,_⟩ := d.sound v
  exact ⟨⟨s,u⟩,z.width⟩

end BM.Table
