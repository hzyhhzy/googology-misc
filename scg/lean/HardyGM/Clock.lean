import HardyGM.First
import HardySplitClock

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

def clockTail (D : Family P A) (R : A → A → Prop) (w : A → ℕ)
    (small : A → Prop) (s : P.Pt) (x : A) :=
  (D.subset (fun y => ¬small y)).rest (Clocked R w) s x

theorem clock_mono {w : A → ℕ} {small : A → Prop} {t : (future s).Pt}
    (e : (clockTail D R w small s x).on t y) : w x ≤ w y :=
  Nat.le_of_not_gt (fun h => e.2 (.inr h))

def startBill (j n k : ℕ) := firstSteps j (n+j+8) k

theorem startBill_le (j n k : ℕ) : startBill j n k ≤ 2*n+6*j+k+41 := by
  unfold startBill firstSteps
  omega

/-- Quantitative version of Upper.first_rule for a clocked family. All
    previous thresholds may be bounded by the current clock when proving
    the residual price estimate. -/
theorem clock_first {b₀ : Charge} (u : a < κo (j+6))
    (v : Shown P M b₀.start n) (z : Shown P M a n) (w : A → ℕ) (small : A → Prop)
    (low : Covered (D.subset small) (Clocked R w) (ticket b₀ j a) M k f)
    (high : ∀ s x, D.on s x → ¬small x → ∃ d e h,
      d+n+2*j+e+8 ≤ f x ∧
      Covered (clockTail D R w small s x) (Clocked R w)
        (ticket b₀ j a) (carryTo M s d) e h ∧
      (∀ y, w x ≤ w y → h y ≤ f y)) :
    Priced D (Clocked R w) (ticket b₀ j (a+1)) M (startBill j n k)
      (fun x => f x+12) := by
  refine Priced.enlarge (first_cases (ticket_large ..) (v.ticket u z) small low ?_)
    (ticket_step _ _ u).le le_rfl
  intro s x i l
  obtain ⟨d,e,h,t,b,r⟩ := high s x i l
  exact ⟨d,e,h,by omega,b,fun _ y c => r y (clock_mono c)⟩

theorem Priced.ticket {b₀ : Charge} (h : Priced D R (Upper.ticket b₀ j a) M c f) :
    Priced D R (Upper.limit b₀ (j+7)) M c f :=
  h.enlarge ((add_lt_add_right (ψ_small (j+6) a) _).le.trans (limit_base ..)) le_rfl

#print axioms clock_first
#print axioms Priced.ticket

end
end SCG.Hardy
