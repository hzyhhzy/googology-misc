import HardyTame

namespace SCG.Hardy
open scoped Classical
noncomputable section


/-- A monotone, positive schedule for inherited prices. -/
structure Envelope where
  val : ℕ → ℕ
  mono : Monotone val
  pos : ∀ n, 0 < val n

instance : CoeFun Envelope (fun _ => ℕ → ℕ) := ⟨Envelope.val⟩

/-- The relative overhead is allowed an arbitrary primitive recursive majorant. -/
structure Amplifier extends Envelope where
  tame : Tame val

instance : CoeFun Amplifier (fun _ => ℕ → ℕ) := ⟨fun f => f.val⟩

namespace Amplifier

variable (F G : Amplifier) (L : Envelope) (p m : ℕ)

def const (c : ℕ) (h : 0 < c := by decide) : Amplifier :=
  ⟨⟨fun _ => c,fun _ _ _ => le_rfl,fun _ => h⟩,Tame.const c⟩

def mul : Amplifier :=
  ⟨⟨fun m => F m * G m,fun _ _ h => Nat.mul_le_mul (F.mono h) (G.mono h),
    fun _ => Nat.mul_pos (F.pos _) (G.pos _)⟩,F.tame.mul G.tame⟩

def scale : Envelope :=
  ⟨fun m => F (p+m)*L m,fun _ _ h => Nat.mul_le_mul (F.mono (Nat.add_le_add_left h _))
    (L.mono h),fun _ => Nat.mul_pos (F.pos _) (L.pos _)⟩

theorem large : L m ≤ F.scale L p m := Nat.le_mul_of_pos_left _ (F.pos _)

theorem times : (F.mul G).scale L p m = F (p+m)*G.scale L p m := Nat.mul_assoc ..

def inc : Amplifier :=
  ⟨⟨fun t => 3*t + F t + 9,fun i j e =>
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 3 e) (F.mono e)) 9,fun _ => by omega⟩,
    (((Tame.const 3).mul Tame.var).add F.tame).add (Tame.const 9)⟩

def ramp : Amplifier :=
  ⟨⟨fun t => F.inc t ^ t,fun i _ h =>
    (Nat.pow_le_pow_left (F.inc.mono h) i).trans (Nat.pow_le_pow_right (F.inc.pos _) h),
    fun _ => Nat.pow_pos (F.inc.pos _)⟩,F.inc.tame.pow Tame.var⟩

theorem step : (3*m + F (p+m) + 9) * F.ramp.scale L p m ≤ F.ramp.scale L p (m+1) := by
  change (3*m+F (p+m)+9)*(F.inc (p+m)^(p+m)*L m) ≤ F.inc (p+(m+1))^(p+(m+1))*L (m+1)
  rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm _ (F.inc (p+m+1)),Nat.mul_assoc]
  have b : 3*m+F (p+m)+9 ≤ F.inc (p+m+1) := by
    apply le_trans _ (F.inc.mono (Nat.le_succ (p+m)))
    change _ ≤ 3*(p+m)+F (p+m)+9
    omega
  exact Nat.mul_le_mul b (Nat.mul_le_mul
    (Nat.pow_le_pow_left (F.inc.mono (Nat.le_succ _)) _) (L.mono (Nat.le_succ _)))

end Amplifier

def unitPrice : Envelope := (Amplifier.const 1).toEnvelope

#print axioms Amplifier.step

end
end SCG.Hardy
