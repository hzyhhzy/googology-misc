import HardyGM.Margins
import HardyLoad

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

variable {T : Layers A} {K : ℕ} {V W Y Z : Family Q A} {B₀ L : Flow T} {w : Lane}
  {H C : Tariff T}
open Upper.Layers

namespace Tariff

def nextWeight (b x : ℕ) := 2*(x*7)*(3*b + b*(2*(x*7)) + 10)^(b+1)

theorem next_mono {a b x y : ℕ} (l : a ≤ b) (u : x ≤ y) :
    nextWeight a x ≤ nextWeight b y := by
  have p := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right 7 u)
  refine Nat.mul_le_mul p ((Nat.pow_le_pow_left ?_ _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ l)))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ l) (Nat.mul_le_mul l p)) _

def heightBound (b : ℕ) (i : ℕ) : ℕ := Nat.rec 1 (fun _ x => nextWeight b x) i

theorem lower_weight (t : T.size x ≤ n) (g : C.gain x ≤ n) (m : H.gain x ≤ d) :
    (H.lower C).gain x ≤ nextWeight n d := by
  have p : H.wrap x ≤ 2*(d*7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ m)
  have b : (H.assembly C).base x ≤ 3*n + n*(2*(d*7)) + 10 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ t) (Nat.mul_le_mul g p)) _
  change H.wrap x * ((H.assembly C).base x*((H.assembly C).base x)^T.size x) ≤ _
  rw [Nat.mul_comm ((H.assembly C).base x),← Nat.pow_succ]
  exact Nat.mul_le_mul p ((Nat.pow_le_pow_left b _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ t)))

theorem weight (t : T.size x ≤ n) (g : C.gain x ≤ n) (i : ℕ) :
    (C.iter i).gain x ≤ heightBound n i := by
  induction i with
  | zero => exact le_refl 1
  | succ i ih => exact lower_weight t g ih

theorem levels (C : Tariff T) (i : ℕ) : (C.iter i).steps + (C.steps+5) = 2^i*(C.steps+5) := by
  induction i with
  | zero => simp [iter,none]
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,← ih]
    change ((1+_+1+_+1)+1+_+1)+_ = _
    omega

theorem next_tame : Tame (fun n => nextWeight n n) := by
  have w := (Tame.const 2).mul (Tame.var.mul (Tame.const 7))
  exact w.mul ((((Tame.const 3).mul Tame.var).add (Tame.var.mul w)).add (Tame.const 10)
    |>.pow (Tame.var.add (Tame.const 1)))

theorem uniform {F : ℕ → ℕ} (u : Tame F) : Tame (fun n => heightBound n (F n)) :=
  Tame.recBound id (fun _ => 1) (fun n _ x => nextWeight n x) (Tame.const 1) u next_tame
    (fun _ _ _ _ e _ h => next_mono e h)

end Tariff

#print axioms Tariff.weight
#print axioms Tariff.levels
#print axioms Tariff.uniform

end
end SCG.Hardy
