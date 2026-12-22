import SCGFixed

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}
open Ordinal
open scoped Ordinal

theorem finite_above (h : a < Λ) : ∃ n : ℕ, a < κo (n+1) := by
  change a < (Cardinal.aleph ω).ord at h
  rw [Cardinal.ord_aleph] at h
  obtain ⟨o,l,m⟩ := (isNormal_omega.lt_iff_exists_lt isSuccLimit_omega0).mp h
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  refine ⟨n,?_⟩
  rw [κo, Ω_ne (by simp)]
  change a < (Cardinal.aleph (↑(n+1 : ℕ))).ord
  rw [Cardinal.ord_aleph]
  exact m.trans (isNormal_omega.strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self _)))

theorem budget_cofinal (h : a < Λ * (Ω₃ + 1)) : ∃ n, a < budget (n+1) := by
  rw [mul_add,mul_one] at h
  rcases lt_or_ge a apex with l|l
  · exact ⟨0,l.trans_le le_self_add⟩
  have u : a - apex < Λ :=
    (add_lt_add_iff_left apex).mp (by rwa [Ordinal.add_sub_cancel_of_le l])
  obtain ⟨n,v⟩ := finite_above u
  exact ⟨n,(Ordinal.add_sub_cancel_of_le l).symm.trans_lt (add_lt_add_right v _)⟩

theorem in_budget {i} (h : C (Λ * (Ω₃ + 1)) i a) : ∃ n, C (budget (n+1)) i a := by
  apply C.recCases (P := fun z => ∃ n, C (budget (n+1)) i z) h
  · exact fun _ g => ⟨0,.base g⟩
  · rintro _ _ _ _ ⟨m,f⟩ ⟨n,g⟩
    exact ⟨max m n,.add (f.mono (budget_mono (by omega))) (g.mono (budget_mono (by omega)))⟩
  · rintro w o l _ r ⟨n,g⟩
    obtain ⟨m,k⟩ := budget_cofinal l
    exact ⟨max m n,.collapse (k.trans_le (budget_mono (by omega)))
      (g.mono (budget_mono (by omega))) r⟩

theorem budget_visible {n : ℕ} : C (budget (n+1)) ↑(0:ℕ) (budget (n+1)) := by
  have l : Λ < budget (n+1) :=
    apex_large.trans_lt (lt_add_of_pos_right _ (Ω_pos _))
  exact budget_ctrl _ _ _ l (by simp)

theorem cut_iff : a < candidate ↔ ∃ n, a < ψ 0 (budget (n+1)) := by
  constructor
  · intro h
    obtain ⟨n,d⟩ := in_budget (C.of_lt h)
    exact ⟨n,d.lower (h.trans (ψ_small 0 _))⟩
  · rintro ⟨n,d⟩
    exact d.trans (psi_strict budget_visible (budget_lt _))

theorem candidate_exp_lt (l : a < candidate) : ω ^ a < candidate := by
  obtain ⟨n,h⟩ := cut_iff.mp l
  let t := budget (n+1)
  have vis : ∀ b ≤ a, C (t+b) ↑(0:ℕ) (t+b) := by
    intro b r
    exact (C.add budget_visible (C.of_lt (r.trans_lt h))).mono le_self_add
  have exp : ∀ b ≤ a, ω ^ b ≤ ψ 0 (t+b) := by
    intro b
    induction b using (wellFounded_lt (α := O)).induction with
    | h b ih =>
      intro r
      rcases isPrincipal_add_iff_zero_or_omega0_opow.mp
          (psi_principal ↑(0:ℕ) (t+b)) with e | ⟨c,e⟩
      · exact ((psi_pos _ _).ne' e).elim
      rw [ψ,← e]
      apply opow_le_opow_right omega0_pos
      apply le_of_not_gt
      intro m
      exact e.ge.not_gt ((ih c m (m.le.trans r)).trans_lt
        (psi_strict (vis c (m.le.trans r)) (add_lt_add_right m _)))
  apply (exp a le_rfl).trans_lt
  apply psi_strict (vis a le_rfl)
  rw [mul_add,mul_one]
  change apex + κo (n+1) + a < apex + Λ
  rw [add_assoc]
  exact add_lt_add_right (Ω_principal _ (below_limit _)
    (l.trans ((ψ_small 0 _).trans (below_limit _)))) _

theorem candidate_epsilon : ω ^ candidate = candidate := by
  rcases isPrincipal_add_iff_zero_or_omega0_opow.mp
      (psi_principal ↑(0:ℕ) (Λ * (Ω₃ + 1))) with e | ⟨c,e⟩
  · exact ((psi_pos _ _).ne' e).elim
  apply le_antisymm _ (right_le_opow _ one_lt_omega0)
  exact (opow_le_opow_right omega0_pos
    (le_of_not_gt fun l => e.ge.not_gt (candidate_exp_lt l))).trans e.le

#print axioms cut_iff
#print axioms candidate_epsilon

end
end SCG.Upper
