import HardyPeakCores
import HardyScaleGraph

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}

variable {H : ℕ → ℕ}

/-- A single uniform bound for both the initial cost and all later
    multipliers. No elementary-height restriction is imposed. -/
def PeakSchedule (H B : ℕ → ℕ) : Prop :=
  ∀ p, 5 ≤ p → ∀ {j : ℕ}, j ≤ 3 → ∀ {P : Frame j} (Y : Family P (CutNode p))
    (M : P.Pt → ℕ) (L : Envelope), Rooted Y CutNode.rel M (chargeAt CutNode.size L) →
    Tiered (LargeCore.active Y) (Records LargeCore.relates peak) M (H p) (B p)
      (fun x => B (p+peak x)*L (peak x))

def pricePhase (r : ℕ) : Amplifier :=
  ⟨⟨fun t => pulse r (t+1),fun _ _ h => pulse.mono _ (Nat.succ_le_succ h),
    fun _ => (Nat.succ_pos _).trans (pulse.above ..)⟩,Tame.phase r⟩

theorem peak_iff : PeakCores H ↔ ∃ r, PeakSchedule H (fun t => pulse r (t+1)) := by
  constructor
  · rintro ⟨G,F,u,⟨f,v,h⟩,a⟩
    obtain ⟨r,k,w⟩ := Tame.both u v
    refine ⟨r,?_⟩
    intro p hp j hj P Y M L z
    exact Tiered.mono (a p hp hj Y M L z) le_rfl (k p)
      (fun x => Nat.mul_le_mul_right _
        ((h p _ _ (Nat.le_add_right ..) le_rfl).trans (w _)))
  rintro ⟨r,b⟩
  exact ⟨_,_,Tame.phase r,TameOn.fixed (pricePhase r),b⟩

theorem PeakSchedule.cores {B : ℕ → ℕ} (u : Tame B) (b : PeakSchedule H B) :
    PeakCores H := by
  obtain ⟨r,h⟩ := u
  refine peak_iff.mpr ⟨r,?_⟩
  intro p hp j hj P Y M L z
  exact Tiered.mono (b p hp hj Y M L z) le_rfl (h _) (fun _ => Nat.mul_le_mul_right _ (h _))

theorem PeakSchedule.growth {B : ℕ → ℕ} (u : Tame B) (b : PeakSchedule H B) (t : Poly H) :
    Exact ∧ ∃ wf : IsWellFounded _ (Next subcubic), letI := wf
      PolyEq scg hardy ∧ PolyEq sscg hardy :=
  (PeakSchedule.cores u b).growth t

theorem PeakSchedule.scale {B : ℕ → ℕ} (u : Tame B) (b : PeakSchedule H B) (t : Tame H) :
    Exact ∧ ∃ wf : IsWellFounded _ (Next subcubic), letI := wf
      ScaleEq scg hardy ∧ ScaleEq sscg hardy :=
  ((PeakSchedule.cores u b).convert t).scale_growth (t.add (Tame.const 7))

#print axioms peak_iff
#print axioms PeakSchedule.growth
#print axioms PeakSchedule.scale

end
end SCG.Hardy
