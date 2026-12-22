import HardyResets

namespace SCG.Hardy
open scoped Classical
noncomputable section

namespace Initial
variable {f g : ℕ → ℕ} {h k n i m j : ℕ}

/-- A fixed number of iterations of the pulse with index q+2, at all sufficiently
large simultaneous bounds on the inputs. -/
def Limit (q : ℕ) (f : ℕ → ℕ) :=
  ∃ c, ∀ n, c ≤ n → ∀ i, i ≤ n → f i ≤ repeatFrom (pulse (q+2)) c n

namespace Limit
variable {q : ℕ}

theorem seq (F : ℕ → ℕ) (a b n : ℕ) :
    repeatFrom F (a+b) n = repeatFrom F b (repeatFrom F a n) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,repeatFrom.last,ih,repeatFrom.last F b]

theorem var : Limit q (fun n => n) := ⟨0,fun _ _ _ h => h⟩

theorem const (c : ℕ) : Limit q (fun _ => c) :=
  ⟨c,fun _ h _ _ => h.trans (repeatFrom.up (pulse.above _) ..)⟩

theorem of_le (a : Limit q f) (h : ∀ n, g n ≤ f n) : Limit q g := by
  obtain ⟨c,b⟩ := a
  exact ⟨c,fun _ e _ l => (h _).trans (b _ e _ l)⟩

theorem comp (a : Limit q f) (b : Limit q g) : Limit q (fun n => f (g n)) := by
  obtain ⟨c,a⟩ := a
  obtain ⟨d,b⟩ := b
  refine ⟨d+c,fun n e i h => ?_⟩
  rw [seq]
  exact a _ ((show c ≤ n by omega).trans (repeatFrom.up (pulse.above _) ..))
    _ (b _ (by omega) _ h)

theorem joint (a : Limit q f) (b : Limit q g) :
    ∃ c, ∀ n, c ≤ n → ∀ i, i ≤ n →
      f i ≤ repeatFrom (pulse (q+2)) c n ∧ g i ≤ repeatFrom (pulse (q+2)) c n := by
  obtain ⟨c,a⟩ := a
  obtain ⟨d,b⟩ := b
  exact ⟨max c d,fun _ e _ h =>
    ⟨(a _ ((le_max_left ..).trans e) _ h).trans (repeatFrom.long (pulse.above _) (le_max_left ..) _),
     (b _ ((le_max_right ..).trans e) _ h).trans (repeatFrom.long (pulse.above _) (le_max_right ..) _)⟩⟩

theorem add (a : Limit q f) (b : Limit q g) : Limit q (fun n => f n + g n) := by
  obtain ⟨c,h⟩ := joint a b
  refine ⟨c+1,fun n e i l => ?_⟩
  obtain ⟨u,v⟩ := h n (by omega) i l
  rw [repeatFrom.last]
  refine le_trans ?_ (pulse.height (by omega : 1 ≤ q+2) _)
  rw [pulse.initial]
  change f i + g i ≤ _
  omega

theorem exp (a : Limit q f) : Limit q (fun n => 2 ^ f n) := by
  obtain ⟨c,h⟩ := a
  refine ⟨c+1,fun n e i l => ?_⟩
  rw [repeatFrom.last]
  exact (Nat.pow_le_pow_right Nat.zero_lt_two (h n (by omega) i l)).trans (pulse.exp (by omega) _)

theorem mul (a : Limit q f) (b : Limit q g) : Limit q (fun n => f n*g n) := by
  refine (a.add b).exp.of_le fun n => ?_
  rw [Nat.pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le

theorem iter (k : ℕ) : Limit q (repeatFrom (pulse (q+2)) k) :=
  ⟨k,fun _ _ _ l => repeatFrom.grow (pulse.mono _) l _⟩

theorem finish (a : Limit q f) : ∃ C, ∀ n, f n ≤ pulse (q+3) (n+C) := by
  obtain ⟨c,b⟩ := a
  exact ⟨c,fun n => (b _ (Nat.le_add_left c n) _ (Nat.le_add_right ..)).trans
    (repeatFrom.long (pulse.above _) (show c ≤ n+c+1 by omega) _)⟩


theorem elementary (q : ℕ) (h : Elementary f) : Limit q f := by
  obtain ⟨k,b⟩ := h
  suffices u : Limit q (tower k) from u.of_le b
  clear b
  induction k with
  | zero => exact var
  | succ _ ih => exact ih.exp

end Limit
end Initial
#print axioms Initial.Limit.finish

end
end SCG.Hardy
