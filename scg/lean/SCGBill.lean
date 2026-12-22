import SCGLedger

namespace SCG.Buchholz
open Ordinal
open scoped Classical Ordinal
noncomputable section
variable {a b t u x y z γ δ θ : O} {j k : ℕ} {i l : Idx} {X Y : Set O}

theorem Window.charge (w : Window γ j X t) (h : a < κo (j+2)) (e : C t ↑j a)
    (c : Hull (fee γ j) X a) : Window γ j X (t + ψ (j+2) a) :=
  w.move (ψ_small (j+2) a) (cost_closed h e (w.large.trans w.past.le))
    (c.psi ((h.trans (below_limit (j+2))).le.trans (w.large.trans le_self_add)) (.base h))

namespace Scale

theorem finish (r : Scale γ j X t a) : Window γ j X (t + extra j a) :=
  r.charge (Ω_principal _ r.small (one_lt_k (j+1))) (r.actual.add (C.one r.pos))
    (r.name.add (Hull.one (r.pos.trans r.below)))

theorem entry (r : Scale γ j X t a) (n : ℕ) : Window γ j X (t + bill j a n) := by
  induction n with
  | zero => simpa only [bill,add_zero] using r.toWindow
  | succ n ih =>
    have e := ih.succ.charge r.small (r.actual.mono (le_self_add.trans le_self_add)) r.name
    simpa only [bill,add_assoc] using e.succ

theorem item (r : Scale γ j X t a) (n : ℕ) :
    ψ j (t + bill j a n) < ψ j (t + extra j a) :=
  (r.entry n).strict (add_lt_add_right (bill_lt r.small n) _)

theorem next_lt (h : b < a) (n : ℕ) :
    t + bill j a n + 1 + extra j b < t + bill j a (n+1) := by
  have h' : extra j b ≤ ψ (j+2) a := psi_mono _ (Order.succ_le_iff.mpr h)
  rw [bill, ← add_assoc t _ 1, ← add_assoc, ← add_assoc]
  exact (add_le_add_right h' _).trans_lt (Order.lt_succ _)

theorem next (r : Scale γ j Y (t + bill j a n + 1) b) (h : b < a) :
    ψ j (t + bill j a n + 1 + extra j b) < ψ j (t + bill j a (n+1)) :=
  r.finish.strict (next_lt h n)

theorem grow (_r : Scale γ j X t a) {m n : ℕ} (h : m ≤ n) :
    ψ j (t + bill j a m) ≤ ψ j (t + bill j a n) :=
  psi_mono _ (add_le_add_right ((bill_mono _ _).monotone h) _)

end Scale

#print axioms Scale.entry
#print axioms Scale.finish
#print axioms Scale.next

end
end SCG.Buchholz
