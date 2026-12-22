import HardyGM.Stages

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

namespace Records
variable {V : Load} {T : StepRate} {time L : A → ℕ} {b₀ : Charge}

def tail (D : Family P A) (R : A → A → Prop) (time : A → ℕ)
    (small : A → Prop) (s : P.Pt) (x : A) :=
  (D.subset (fun y => ¬small y)).rest (Records R time) s x

theorem later {small : A → Prop} {t : (future s).Pt}
    (u : (tail D R time small s x).on t y) : time x < time y :=
  Nat.lt_of_not_ge (fun l => u.2 (.inr l))

theorem excluded {small : A → Prop} {t : (future s).Pt}
    (u : (tail D R time small s x).on t y) : ¬R x y :=
  fun h => u.2 (.inl h)

/-- Only a pointwise upper price is needed. The internal label size need
    not be monotone in the size of the source. -/
theorem individual (u : a < κo (j+6)) (v : Shown P M b₀.start n)
    (z : Shown P M a n) (m : n+j ≤ V.size 0) (small : A → Prop)
    (ll : ∀ x, 0 < L x)
    (low : Covered (D.subset small) (Records R time) (ticket b₀ j a) M (V.setup T)
        (fun x => V.pay T (time x) * L x))
    (high : ∀ s x, D.on s x → ¬small x → ∃ d e h,
      d+e ≤ V.pay T (time x) * L x ∧
      Covered (tail D R time small s x) (Records R time) (ticket b₀ j a) (carryTo M s d) e h ∧
      (∀ t y, (tail D R time small s x).on t y → h y ≤ V.pay T (time y) * L y)) :
    Priced D (Records R time) (ticket b₀ j (a+1)) M (V.opening T)
      (fun x => (100*V.pay T (time x)+100) * L x) := by
  let f := fun x => 99*(V.pay T (time x)*L x)+80
  have v' := v.ticket u z
  have h : Covered (D.subset small) (Records R time) (ticket b₀ j a) M (V.setup T) f := by
    intro Q q N p i g
    exact (low q N p i g).relax le_rfl le_rfl (fun _ => le_rfl) (by intro x;unfold f;omega)
  have r : Priced D (Records R time) (fee (fee (ticket b₀ j a) j + 1) j) M
      (startBill j n (V.setup T)) (fun x => f x+12) := by
    apply first_cases (ticket_large ..) v' small h
    intro s x i p
    obtain ⟨d,e,g,k,b,l⟩ := high s x i p
    refine ⟨d,e,g,?_,b,?_⟩
    · have := (V.grow (Nat.zero_le (time x))).trans ((V.pay_size T _).trans
        (Nat.le_mul_of_pos_right _ (ll x)))
      unfold f
      omega
    intro t y h
    have := l t y h
    unfold f
    omega
  refine r.relax ?_ (ticket_step _ _ u).le (fun _ => le_rfl) ?_
  · have := startBill_le j n (V.setup T)
    have e := V.setup_size T
    unfold Load.opening
    omega
  intro x
  rw [Nat.add_mul,Nat.mul_assoc]
  unfold f
  have := ll x
  omega

end Records
#print axioms Records.individual
end
end SCG.Hardy
