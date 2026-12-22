import HardyNest

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace StepRate
variable (T : StepRate) {m m' c c' g g' d d' : ℕ}

/-- Three finite counters, in order of priority from right to left.
    m controls the numerical parameters of the current subproblem. -/
def room (m c g d : ℕ) :=
  T.next.next.allot d (T.next.allot g (T.allot c m))

theorem room_growth {M C G D : ℕ → ℕ} (a : Tame M) (b : Tame C) (k : Tame G) (l : Tame D) :
    Tame (fun n => T.room (M n) (C n) (G n) (D n)) :=
  T.next.next.allotted l (T.next.allotted k (T.allotted b a))

theorem room_mono (a : m ≤ m') (b : c ≤ c') (u : g ≤ g') (v : d ≤ d') :
    T.room m c g d ≤ T.room m' c' g' d' :=
  T.next.next.increase v (T.next.increase u (T.increase b a))

theorem room_ge (m c g d : ℕ) : m ≤ T.room m c g d :=
  (T.above c m).trans ((T.next.above g _).trans (T.next.next.above d _))

theorem cuff (a : m' ≤ T m) (b : c' < c) :
    T (T.room m' c' g d) ≤ T.room m c g d := by
  have t := T.through T T.single
  have u := T.through T.next t
  exact (T.absorb_all T.next.next u _ _).trans (T.next.next.increase le_rfl
    ((T.absorb_all T.next t _ _).trans (T.next.increase le_rfl (T.one_more b a))))

theorem genus (a : m' ≤ T m) (b : c' ≤ T m) (u : g' < g) :
    T (T.room m' c' g' d) ≤ T.room m c g d := by
  have t := T.through T T.single
  have l := T.through T.next t
  have h : T.allot c' m' ≤ T.next (T.allot c m) :=
    (T.up _).le.trans ((T.overflow b a).trans (T.next.mono (T.above _ _)))
  exact (T.absorb_all T.next.next l _ _).trans (T.next.next.increase le_rfl
    ((T.next_dominates _).trans (T.next.one_more u h)))

theorem clock (a : m' ≤ T m) (b : c' ≤ T m) (u : g' ≤ T m) (v : d' < d) :
    T (T.room m' c' g' d') ≤ T.room m c g d := by
  have h : T.allot c' m' ≤ T.next m := (T.up _).le.trans (T.overflow b a)
  have k := T.next.overflow (u.trans (T.next_dominates m)) h
  have e : m ≤ T.next.allot g (T.allot c m) := (T.above _ _).trans (T.next.above _ _)
  exact (T.next_dominates _).trans ((T.next.next_dominates _).trans
    (T.next.next.one_more v ((T.next.up _).le.trans (k.trans (T.next.next.mono e)))))

/-- A rate for all paths starting with four coordinates bounded by n.
    The three dimensions are fixed, while the number of nested calls is not. -/
def total (n : ℕ) := T.room n n n n

theorem total_tame : Tame T.total := T.room_growth Tame.var Tame.var Tame.var Tame.var

theorem total_mono : Monotone T.total :=
  fun _ _ e => T.room_mono e e e e

end StepRate

#print axioms StepRate.cuff
#print axioms StepRate.genus
#print axioms StepRate.clock
#print axioms StepRate.total_tame

end
end SCG.Hardy
