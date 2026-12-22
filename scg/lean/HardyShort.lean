import HardyName

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}

/-- A logarithmic budget for the number of symbols and largest subscript. -/
def Short (d : ℕ) (a : O) := Named (2^d) a

namespace Short

theorem of_name (h : Named d a) : Short d a := h.more Nat.lt_two_pow_self.le

theorem more (h : Short d a) (l : d ≤ e) : Short e a :=
  Named.more h (Nat.pow_le_pow_right Nat.zero_lt_two l)

theorem zero (d : ℕ) : Short d 0 := Named.zero.more (Nat.zero_le _)
theorem unit (d : ℕ) : Short d 1 := Named.unit.more (Nat.two_pow_pos _)
theorem cardinal (l : j ≤ d) : Short d (κo j) :=
  (Named.cardinal _).more ((Nat.succ_le_succ l).trans Nat.lt_two_pow_self)

theorem add (h : Short d a) (g : Short d b) : Short (d+1) (a+b) := by
  apply (Named.add h g).more
  rw [Nat.pow_succ];omega

theorem add_one (h : Short d a) : Short (d+1) (a+1) := h.add (unit _)

theorem psi (h : Short d a) (v : C a ↑j a) (l : j ≤ d) : Short (d+1) (ψ j a) := by
  have q : Named (2^d+j+1) (ψ j a) := Named.collapse h v
  apply q.more
  have u : d < 2^d := Nat.lt_two_pow_self
  rw [Nat.pow_succ]
  omega

theorem charge (h : Short d a) (v : a < κo (j+2)) (l : j+2 ≤ d) :
    Short (d+1) (ψ (j+2) a) := h.psi (.base v) l

theorem raised (h : Short d a) (v : a < κo (j+2)) (l : j+2 ≤ d) :
    Short (d+2) (extra j a) :=
  h.add_one.charge (Ω_principal _ v (one_lt_k (j+1))) (by omega)

theorem pay (h : Short d a) (v : a < κo (j+2)) (l : j+2 ≤ d) (n : ℕ) :
    Short (d+3*n) (bill j a n) := by
  induction n with
  | zero => exact zero _
  | succ n ih =>
    rw [bill,show d+3*(n+1) = d+3*n+1+1+1 by omega]
    exact (ih.add_one.add ((h.charge v l).more (by omega))).add_one

theorem total {X} (w : Scale γ j X t a) (h : Short d a) (r : Short d t) (l : j+2 ≤ d) :
    Short (d+4) (ψ j (t + extra j a)) :=
  ((r.more (show d ≤ d+2 by omega)).add (h.raised w.small l)).psi w.finish.self (by omega)

theorem openAt {X} (w : Scale γ j X t a) (h : Short d a) (r : Short d t) (l : j+2 ≤ d)
    (n : ℕ) : Short (d+3*n+2) (t+bill j a n+1) ∧
      Short (d+3*n+2) (ψ j (t+bill j a n)) := by
  have e := (r.more (Nat.le_add_right d (3*n))).add (h.pay w.small l n)
  exact ⟨e.add_one,e.psi (w.entry n).self (by omega)⟩

end Short

#print axioms Short.total
#print axioms Short.openAt

end
end SCG.Hardy
