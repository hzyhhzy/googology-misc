import HardyGM.Amounts
import HardyLoad
import HardyStamps
import HardyEnvelope

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

namespace Load

variable (V : Load) (T : StepRate) (L : Envelope)

def opening := 100*V.setup T + 100
def limitAt (t : ℕ) := V.pay T t * L t
def price (t : ℕ) := 100*V.limitAt T L t + 100

theorem afford (t : ℕ) : V.size 0 ≤ V.limitAt T L t :=
  (V.grow (Nat.zero_le t)).trans ((V.pay_size T t).trans (Nat.le_mul_of_pos_right _ (L.pos t)))

theorem prior (t : ℕ) : V.setup T ≤ V.limitAt T L t :=
  (V.setup_le T t).trans (Nat.le_mul_of_pos_right _ (L.pos t))

theorem start_ge : V.size 0 ≤ V.opening T := by
  have e := V.setup_size T
  unfold opening
  omega

theorem current (t : ℕ) : V.opening T ≤ V.price T L t :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (V.prior T L t)) _

theorem bounded (t : ℕ) :
    V.price T L t ≤ (100 * T.total (V.size t+1) +100) * L t := by
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (V.absolute T t)))
    (Nat.le_mul_of_pos_right _ (L.pos _))

variable {T V} {W : Load} {x t : ℕ}

theorem Low.available (h : V.Low W T) (t : ℕ) :
    T (W.pay T t) * L t ≤ V.limitAt T L t := Nat.mul_le_mul_right _ (h.pay t)

theorem High.available (h : V.High W T x) (u : x < t) :
    T (W.pay T t) * L t ≤ V.limitAt T L t := Nat.mul_le_mul_right _ (h.budget u.le)

theorem High.charge (h : V.High W T x) :
    T (W.setup T) * L x ≤ V.limitAt T L x := Nat.mul_le_mul_right _ h.setup

end Load

namespace Stamped

variable {D : Family P (Stamped A)} {L : Envelope} {V W : Load} {T : StepRate}
  {s : P.Pt} {x : Stamped A}

def tail (D : Family P (Stamped A)) (R : A → A → Prop)
    (small : Stamped A → Prop) (s : P.Pt) (x : Stamped A) :=
  (D.subset (fun y => ¬small y)).rest (rel R) s x

theorem later {small : Stamped A → Prop} {t : (future s).Pt} {y : Stamped A}
    (u : (tail D R small s x).on t y) : x.1 < y.1 :=
  Nat.lt_of_not_ge (fun l => u.2 (.inr l))

theorem excluded {small : Stamped A → Prop} {t : (future s).Pt} {y : Stamped A}
    (u : (tail D R small s x).on t y) : ¬R x.2 y.2 :=
  fun h => u.2 (.inl h)

/-- One surface step. Arbitrary first-object information d kept by the
    frame is paid for exactly once, even if it contains old labels. -/
theorem stage {b₀ : Charge} (u : a < κo (j+6))
    (v : Shown P M b₀.start n) (z : Shown P M a n)
    (m : n+j ≤ V.size 0) (small : Stamped A → Prop)
    (low : Covered (D.subset small) (rel R) (ticket b₀ j a) M (V.setup T)
        (fun x => V.limitAt T L x.1))
    (high : ∀ s x, D.on s x → ¬small x → ∃ d e h,
      d+e ≤ V.limitAt T L x.1 ∧
      Covered (tail D R small s x) (rel R) (ticket b₀ j a) (carryTo M s d) e h ∧
      (∀ y, x.1 < y.1 → h y ≤ V.limitAt T L y.1)) :
    Priced D (rel R) (ticket b₀ j (a+1)) M (V.opening T)
      (fun x => V.price T L x.1) := by
  let f : Stamped A → ℕ := fun x => 99*V.limitAt T L x.1+80
  have v' := v.ticket u z
  have h : Covered (D.subset small) (rel R) (ticket b₀ j a) M (V.setup T) f := by
    intro Q q N p i g
    exact (low q N p i g).relax le_rfl le_rfl (fun _ => le_rfl) (by intro x;unfold f;omega)
  have r : Priced D (rel R) (fee (fee (ticket b₀ j a) j + 1) j) M
      (startBill j n (V.setup T)) (fun x => f x+12) := by
    apply first_cases (ticket_large ..) v' small h
    intro s x i p
    obtain ⟨d,e,g,k,b,l⟩ := high s x i p
    refine ⟨d,e,g,?_,b,?_⟩
    · have := V.afford T L x.1
      unfold f
      omega
    intro t y h
    have := l y (later h)
    unfold f
    omega
  refine r.relax ?_ (ticket_step _ _ u).le (fun _ => le_rfl) ?_
  · have := startBill_le j n (V.setup T)
    have e := V.setup_size T
    unfold Load.opening
    omega
  intro x
  unfold f Load.price
  omega

end Stamped

#print axioms Load.High.available
#print axioms Stamped.stage

end
end SCG.Hardy
