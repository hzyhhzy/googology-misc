import SCGRank
import SCGRelayBound

namespace SCG
noncomputable section
open scoped Classical
open IsWellFounded
variable {A B C : Type} {R : A → A → Prop} {S : B → B → Prop} {T : C → C → Prop}
  {α β γ : Ordinal.{0}} {x : A}

open Buchholz
open scoped Ordinal Cardinal

/-- Includes both existence assertions. No assumption of well-foundedness is implicit. -/
def Exact : Prop :=
  ∃ wf : IsWellFounded _ (Next subcubic),
    letI := wf
    letI := wf_iff.mp wf
    mot subcubic = bmsOrdinal ∧
    mot simple = bmsOrdinal ∧
    bmsOrdinal =
      psi ↑(0 : ℕ) ((Cardinal.aleph ω).ord * ((Cardinal.aleph 3).ord + 1))

theorem exact_iff : Exact ↔ Bounded simple candidate := by
  constructor
  · rintro ⟨wf,_,e,_⟩
    letI := wf_iff.mp wf
    exact bounded_iff.mpr (e.trans bms_eq_psi).le
  · intro h
    letI := h.wf
    letI wf := wf_iff.mpr h.wf
    have e : mot simple = bmsOrdinal :=
      (le_antisymm h.le Relay.simple_lower).trans bms_eq_psi.symm
    exact ⟨wf,(mot_simple wf).trans e,e,explicit_endpoint⟩

theorem exact_iff_subcubic : Exact ↔ Bounded subcubic bmsOrdinal := by
  rw [exact_iff, bms_eq_psi]
  exact ⟨fun h => h.reflect stars reflects_stars,
    fun h => h.reflect Subtype.val (fun _ _ e => e)⟩

theorem exact_iff_exclusion :
    Exact ↔ ∀ x : SimpleCode, ∃ β < candidate, Bounded (remainder simple x) β :=
  exact_iff.trans bounded_iff_after

theorem least_bound {α : Ordinal.{0}} (h : Bounded subcubic α) : bmsOrdinal ≤ α := by
  letI := h.wf
  exact Relay.lower.trans h.le

#print axioms exact_iff
#print axioms exact_iff_subcubic
#print axioms exact_iff_exclusion
#print axioms least_bound

end
end SCG
