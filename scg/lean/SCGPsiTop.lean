import SCGPsi

namespace SCG.Buchholz
open Ordinal Order
open scoped Ordinal Cardinal
noncomputable section

variable {i j : Idx} {α β x y : O}

theorem omega_lt_Ω (h : (↑(0 : ℕ) : Idx) < i) : ω < Ω i := by
  rw [Ω_ne_of_lt h,← Cardinal.ord_aleph0,Cardinal.ord_lt_ord]
  apply Cardinal.aleph0_lt_aleph.mpr
  exact (show subscript ↑(0 : ℕ) = 0 from Nat.cast_zero).symm.trans_lt (subscript_strict h)

theorem opow_Ω (h : (↑(0 : ℕ) : Idx) < i) : ω ^ Ω i = Ω i := by
  have u := omega_lt_Ω h
  have p : IsPrincipal (· ^ ·) (Ω i) := by
    rw [Ω_ne_of_lt h]
    exact isPrincipal_opow_ord (κ_infinite i)
  exact op_eq_self_of_isPrincipal u (isNormal_opow one_lt_omega0) p
    (isSuccLimit_of_isPrincipal_add (one_lt_omega0.trans u) (Ω_principal i))

theorem opow_Λ : ω ^ Λ = Λ := opow_Ω (WithTop.coe_lt_top _)
theorem opow_Ω₃ : ω ^ Ω₃ = Ω₃ := opow_Ω (WithTop.coe_lt_coe.mpr (by decide))

def tower (α : O) : O := ω ^ (Λ + α)

theorem tower_mono : StrictMono tower := fun _ _ h =>
  (opow_lt_opow_iff_right one_lt_omega0).mpr (add_lt_add_right h _)

theorem Λ_le_tower (x : O) : Λ ≤ tower x :=
  opow_Λ.ge.trans (opow_le_opow_right omega0_pos le_self_add)

theorem Ω₃_lt_Λ : Ω₃ < Λ :=
  (le_psi _ 0).trans_lt (psi_lt_Ω (WithTop.coe_lt_top _) 0)

theorem tower_upper (ih : ∀ β < α, psi ⊤ β = tower β) (h : C α ⊤ x) : x < tower α := by
  apply C.recCases (P := fun z => z < tower α) h
  · exact fun _ g => g.trans_le (Λ_le_tower _)
  · exact fun _ _ _ _ a b => isPrincipal_add_omega0_opow _ a b
  intro i b l _ _ _
  cases i using WithTop.recTopCoe with
  | top => exact (ih b l).trans_lt (tower_mono l)
  | coe p => exact (psi_lt_Ω (WithTop.coe_lt_top _) _).trans_le (Λ_le_tower α)

theorem tower_principal {x : O} (p : Principal x) (g : Λ ≤ x) (l : x < tower α) :
    ∃ b < α, x = tower b := by
  rcases isPrincipal_add_iff_zero_or_omega0_opow.mp p with rfl|⟨z,rfl⟩
  · exact (g.not_gt (Ω_pos _)).elim
  have v : Λ ≤ z := by
    apply le_of_not_gt
    intro u
    exact g.not_gt (((opow_lt_opow_iff_right one_lt_omega0).mpr u).trans_eq opow_Λ)
  refine ⟨z - Λ,?_,?_⟩
  · have m := (opow_lt_opow_iff_right one_lt_omega0).mp l
    exact (add_lt_add_iff_left Λ).mp (by rwa [Ordinal.add_sub_cancel_of_le v])
  unfold tower
  rw [Ordinal.add_sub_cancel_of_le v]

theorem tower_lower (u : α ≤ Λ) (ih : ∀ β < α, psi ⊤ β = tower β) {x : O}
    (l : x < tower α) : C α ⊤ x := by
  rcases lt_or_ge x Λ with g|g
  · exact .base g
  by_cases p : Principal x
  · obtain ⟨b,r,rfl⟩ := tower_principal p g l
    rw [← ih b r]
    exact C.collapse r (.base (r.trans_le u)) (.base (r.trans_le u))
  obtain ⟨a,ha,b,hb,e⟩ := exists_lt_add_of_not_isPrincipal_add p
  have ca := tower_lower u ih (ha.trans l)
  have cb := tower_lower u ih (hb.trans l)
  rw [← e]
  exact ca.add cb
termination_by x

theorem psi_top {α : O} (u : α ≤ Λ) : psi ⊤ α = tower α := by
  induction α using (wellFounded_lt (α := O)).induction with
  | h α ih =>
    have m : ∀ β < α, psi ⊤ β = tower β := fun b h => ih b h (h.le.trans u)
    apply le_antisymm
    · exact psi_le fun h => lt_irrefl _ (tower_upper m h)
    exact le_of_not_gt fun l => psi_not_mem _ _ (tower_lower u m l)

theorem psi_top_Ω₃ : psi ⊤ Ω₃ = Λ * Ω₃ := by
  rw [psi_top Ω₃_lt_Λ.le,tower,opow_add,opow_Λ,opow_Ω₃]

def candidate : O := psi ↑(0 : ℕ) (Λ * (Ω₃ + 1))

#print axioms psi_top_Ω₃
end
end SCG.Buchholz
