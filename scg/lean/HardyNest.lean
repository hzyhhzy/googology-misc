import HardyTame

namespace SCG.Hardy
open scoped Classical
noncomputable section


/-- A monotone majorant for all numerical work in a single reduction. -/
structure StepRate where
  run : ℕ → ℕ
  up : ∀ n, n < run n
  mono : Monotone run
  tame : Tame run

instance : CoeFun StepRate (fun _ => ℕ → ℕ) := ⟨StepRate.run⟩

namespace StepRate
variable (T U : StepRate) {m n i j : ℕ} {f g : ℕ → ℕ}

theorem upper (h : Tame f) : ∃ T : StepRate, ∀ n, f n ≤ T n := by
  obtain ⟨k,b⟩ := h
  exact ⟨⟨_, fun n => (Nat.lt_succ_self n).trans (pulse.above k _),
    fun _ _ l => pulse.mono k (Nat.succ_le_succ l),Tame.phase k⟩,b⟩

theorem counted (a : Tame f) (b : Tame g) :
    Tame (fun n => repeatFrom T (f n) (g n)) := by
  let q : ℕ → ℕ → ℕ → ℕ := fun _ _ x => T x
  have h := Tame.recBound (fun x => x) g q b a T.tame
    (fun _ _ _ _ _ _ e => T.mono e)
  refine h.of_le fun n => ?_
  suffices e : ∀ i, repeatFrom T i (g n) = Nat.rec (g n) (q n) i from (e _).le
  intro i
  induction i with
  | zero => rfl
  | succ i z =>
    rw [repeatFrom.last,z]

/-- Reserve two applications per unit of the current finite counter. -/
def allot (i m : ℕ) := repeatFrom T (2*i) m

theorem allotted (a : Tame f) (b : Tame g) : Tame (fun n => T.allot (f n) (g n)) :=
  T.counted ((Tame.const 2).mul a) b

theorem above (i m : ℕ) : m ≤ T.allot i m := repeatFrom.up T.up m _

theorem increase (a : i ≤ j) (b : m ≤ n) : T.allot i m ≤ T.allot j n :=
  repeatFrom.shift T.up T.mono (Nat.mul_le_mul_left _ a) b

theorem one_more (a : i < j) (b : m ≤ T n) : T (T.allot i m) ≤ T.allot j n := by
  have h : T (T.allot i m) ≤ repeatFrom T (2*i+2) n := by
    rw [repeatFrom.last]
    exact T.mono (repeatFrom.grow T.mono b (2*i))
  exact h.trans (repeatFrom.long T.up (by omega : 2*i+2 ≤ 2*j) n)

/-- A descent in the next counter permits resetting the current counter. -/
def next : StepRate where
  run m := T.allot (T m+1) m
  up m := (T.up m).trans_le ((T.mono (T.above 0 m)).trans
    (T.one_more (by omega : 0 < T m+1) (T.up m).le))
  mono _ _ e := T.increase (Nat.succ_le_succ (T.mono e)) e
  tame := T.allotted (T.tame.add (Tame.const 1)) Tame.var

theorem next_dominates (m : ℕ) : T m ≤ T.next m :=
  (T.mono (T.above 0 m)).trans (T.one_more (Nat.succ_pos _) (T.up m).le)

theorem overflow (a : i ≤ T n) (b : m ≤ T n) : T (T.allot i m) ≤ T.next n :=
  T.one_more (Nat.lt_succ_of_le a) b

def Absorbs : Prop := ∀ n, T (U n) ≤ U (T n)

theorem absorb_all (v : T.Absorbs U) (i n : ℕ) :
    T (U.allot i n) ≤ U.allot i (T n) := by
  unfold allot
  generalize 2*i = k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [repeatFrom.last,repeatFrom.last]
    exact (v _).trans (U.mono ih)

theorem through (v : T.Absorbs U) : T.Absorbs U.next :=
  fun _ => (T.absorb_all U v _ _).trans
    (U.increase (Nat.succ_le_succ (U.mono (T.up _).le)) le_rfl)

theorem single : T.Absorbs T := fun _ => le_rfl

end StepRate

#print axioms StepRate.next
#print axioms StepRate.through

end
end SCG.Hardy
