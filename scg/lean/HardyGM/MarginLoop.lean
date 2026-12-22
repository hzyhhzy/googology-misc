import HardyGM.MarginLimit

namespace SCG.Hardy
open scoped Classical
noncomputable section

namespace Initial
variable {f g : ℕ → ℕ} {h k n i m j : ℕ}

namespace Limit
variable {q : ℕ} {T : StepRate}

theorem one (q : ℕ) : Limit q (pulse (q+2)) := iter 1

theorem loops {F : ℕ → ℕ}
    (a : ∀ n, k ≤ n → ∀ i, i ≤ n → F i ≤ repeatFrom (pulse (q+2)) k n)
    (l : k ≤ n) (b : i ≤ n) (d : ℕ) :
    repeatFrom F d i ≤ repeatFrom (pulse (q+2)) (k*d) n := by
  induction d with
  | zero => simpa [repeatFrom] using b
  | succ d ih =>
    rw [repeatFrom.last,Nat.mul_succ,seq]
    exact a _ (l.trans (repeatFrom.up (pulse.above _) ..)) _ ih

theorem counted {F : ℕ → ℕ} (a : Limit q F) (b : Limit (q+1) f) (c : Limit (q+1) g) :
    Limit (q+1) (fun n => repeatFrom F (f n) (g n)) := by
  obtain ⟨k,a⟩ := a
  refine ((one (q+1)).comp (((const k).add c).add ((const k).mul b))).of_le fun n => ?_
  let v := k+g n+k*f n
  refine (loops a (show k ≤ v by unfold v;omega) (show g n ≤ v by unfold v;omega) (f n)).trans ?_
  exact repeatFrom.long (pulse.above _) (show k*f n ≤ v+1 by unfold v;omega) _

theorem raise (a : Limit q f) : Limit (q+1) f := by
  have x := a.counted (const 1) var
  exact x

theorem allot (a : Limit q T) (b : Limit (q+1) f) (c : Limit (q+1) g) :
    Limit (q+1) (fun n => T.allot (f n) (g n)) :=
  a.counted ((const 2).mul b) c

theorem next (a : Limit q T) : Limit (q+1) T.next :=
  a.allot (a.raise.add (const 1)) var

theorem width (a : Limit q T) : Limit (q+2) (fun n => T.room n n n 0+1) :=
  (a.next.allot var (a.allot var var).raise).add (const 1)

end Limit

def ladder (h : ℕ) : StepRate where
  run := tower (h+1)
  up n := (tower.id_le _ _).trans_lt (tower.step h n)
  mono _ _ := tower.rise _
  tame := Tame.scale _

theorem step_of_elem (h : Elementary f) :
    ∃ T : StepRate, (∀ n, f n ≤ T n) ∧ Limit 0 T := by
  obtain ⟨k,b⟩ := h
  exact ⟨ladder k,fun n => (b n).trans (tower.step ..).le,
    Limit.elementary 0 ⟨k+1,fun _ => le_rfl⟩⟩

end Initial
#print axioms Initial.Limit.width

end
end SCG.Hardy
