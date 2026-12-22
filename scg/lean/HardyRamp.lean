import HardyEnvelope
import HardyQuota
import HardyRooted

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

/-- L m controls every item of size strictly smaller than m. -/
def chargeAt (t : A → ℕ) (L : Envelope) : A → ℕ := fun x => L (t x+1)
def payAt (t : A → ℕ) (L : Envelope) : A → ℕ := fun x => L (t x)

variable (F : Amplifier) (L : Envelope) (p : ℕ)

theorem ramp_room (m : ℕ) :
    3*m + F.scale (F.ramp.scale L p) p m + F.ramp.scale L p m + 7 ≤
    F.ramp.scale L p (m+1) := by
  apply le_trans _ (F.step L p m)
  let z := F.ramp.scale L p m
  change 3*m + F (p+m)*z + z+7 ≤ (3*m + F (p+m)+9)*z
  have a := show 0 < z from (F.ramp.scale L p).pos m
  have b := Nat.le_mul_of_pos_right (3*m) a
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem ramp_enough (T : Parts D R) :
    Enough T (chargeAt T.size (F.ramp.scale L p))
      (payAt T.size (F.scale (F.ramp.scale L p) p)) := by
  constructor
  · intro x
    have a := ramp_room F L p (T.size x)
    unfold chargeAt payAt
    omega
  intro x y h
  have a := ramp_room F L p (T.size x)
  have u := (F.ramp.scale L p).mono (show T.size y + 1 ≤ T.size x from T.drop h)
  unfold chargeAt payAt
  omega

theorem AtStage.minimal {b : Allowance} {i : ℕ} (dim : j ≤ b.limit) (T : Parts D R)
    (rule : LiveRule T (budget (b.layer i)) M (b.setup i)
      (chargeAt T.size (F.ramp.scale L p)) (payAt T.size (F.scale (F.ramp.scale L p) p))) :
    AtStage D R M b (i+1) (chargeAt T.size (F.ramp.scale L p)) := by
  have h := from_fee (rooted_minimal rule (ramp_enough F L p T) (budget_large _)
    (budget_ctrl _) (Short.of_name (Named.index (b.layer i))))
  have o := b.next i
  have t := b.pay i
  exact Tiered.join h (by omega) (by omega)

#print axioms AtStage.minimal

end
end SCG.Hardy
