import HardyPeaks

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

variable {w : A → ℕ} {C : ℕ → ℕ}

/-- Moving to size records only costs one fee stage. The fresh test for the
    original family is unchanged. The counter decreases on all skipped steps. -/
theorem Tiered.records (h : Tiered D (Records R w) M k c f) (b : BallBound R w C) :
    Tiered D R M (k+j+4) (c+k+j+3*C 0+14) (Peaks.billAt w C f) := by
  apply from_fee
  intro s
  obtain ⟨a,ha,z⟩ := h s
  let d' := M s + c + k + j + 9
  have hz := z.more (show M s+c ≤ d' by unfold d'; omega)
  have hb : Short d' (budget k + 1) :=
    (budget_short (show k+6 ≤ k+6 from le_rfl)).add_one.more (by unfold d';omega)
  refine ⟨_,ψ_small _ _,Peaks.carry b (budget_large k) (budget_ctrl k)
    hz ha hb (show j+2 ≤ d' by unfold d';omega) (n := 0) trivial
    (fun _ h => h) (by simp) ?_⟩
  simp only [List.length_nil,Nat.sub_zero]
  unfold d'
  omega

/-- The strict size-record relation can use clocks that need only be
    nondecreasing. This allows multiple projected pieces at the current time. -/
def Clocked (R : A → A → Prop) (w : A → ℕ) (x y : A) :=
  R x y ∨ w y < w x

theorem Sized.strengthen {U : A → A → Prop} (t : ∀ x y, R x y → U x y)
    {s : P.Pt} {l : List A} {d : ℕ} {a : O} (h : Sized D R γ M f s l a d) :
    Sized D U γ M f s l a d := by
  refine Sized.mk h.name h.size ?_
  intro s' x m u r
  obtain ⟨b,v,z⟩ := h.step m u (fun y e w => r y e (t _ _ w))
  exact ⟨b,v,strengthen t z⟩
termination_by a
decreasing_by exact v

theorem Tiered.clocked (h : Tiered D (Clocked R w) M k c f) (b : BallBound R w C) :
    Tiered D R M (k+j+4) (c+k+j+3*C 0+14) (Peaks.billAt w C f) := by
  apply Tiered.records _ b
  intro s
  obtain ⟨a,v,h'⟩ := h s
  exact ⟨a,v,h'.strengthen (fun _ _ z => z.imp id (fun e => e.le))⟩

#print axioms Tiered.records
#print axioms Tiered.clocked

end
end SCG.Hardy
