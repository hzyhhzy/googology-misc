import SCGValue

/-! Recovering arguments of collapses from the value of a sum.
These facts handle swallowed left summands of ordinal addition. -/
namespace SCG.Buchholz
open F Ordinal Order
open scoped Ordinal Cardinal
noncomputable section

variable {i j : Idx} {a b t u x y : F} {α β γ δ ξ η : O}

theorem principal_eq_summand (h : Principal (α + β)) : α = α + β ∨ β = α + β := by
  by_cases m : α = α + β
  · exact .inl m
  right
  apply le_antisymm le_add_self
  exact le_of_not_gt fun l => (lt_irrefl _ (h (lt_of_le_of_ne le_self_add m) l)).elim

theorem C.suffix (h : C α i γ) (e : γ = ξ + η) : C α i η := by
  refine C.recCases (P := fun z => ∀ ⦃a b⦄, z = a + b → C α i b) h ?_ ?_ ?_ e
  · rintro z l a b rfl
    exact .base (le_add_self.trans_lt l)
  · intro x y _ hy ix iy a b r
    rcases le_total x a with m|m
    · rw [← Ordinal.add_sub_cancel_of_le m,add_assoc] at r
      exact iy (add_left_cancel r)
    rw [← Ordinal.add_sub_cancel_of_le m, add_assoc] at r
    exact (add_left_cancel r) ▸ (ix (Ordinal.add_sub_cancel_of_le m).symm).add hy
  intro j x l g r _ a b t
  have p := psi_principal j x
  rcases principal_eq_summand (show Principal (a+b) by rwa [← t]) with f|f
  · have z : b = 0 := by
      apply add_left_cancel (a := a)
      rwa [add_zero,eq_comm]
    rw [z]
    exact .base (Ω_pos _)
  rw [f,← t]
  exact .collapse l g r

theorem C.head (h : C α i γ) (e : γ = δ + η) (p : Principal δ) (t : η < γ) :
    C α i δ := by
  refine C.recCases (P := fun z => ∀ ⦃b⦄, z = δ + b → b < z → C α i δ) h ?_ ?_ ?_ e t
  · rintro x l b rfl _
    exact .base (le_self_add.trans_lt l)
  · intro x y _ _ ix iy b r k
    rcases lt_or_ge x δ with m|m
    · have g : δ ≤ y := by
        apply le_of_not_gt
        intro l
        exact (p m l).not_ge (le_self_add.trans_eq r.symm)
      rw [p.add_eq_right_of_le m g] at r k
      exact iy r k
    have e' := (Ordinal.add_sub_cancel_of_le m).symm
    have z : x - δ + y = b := by
      rw [e',add_assoc] at r
      exact add_left_cancel r
    have u : x - δ ≤ b := z ▸ le_self_add
    have g : x - δ < δ * ω := by
      rw [r] at k
      exact u.trans_lt (lt_of_not_ge fun h => k.ne (add_eq_right_iff_mul_omega0_le.mpr h).symm)
    apply ix e'
    rw [e',Ordinal.add_sub_cancel]
    apply lt_of_le_of_ne le_add_self
    exact fun w => g.not_ge (add_eq_right_iff_mul_omega0_le.mp w.symm)
  intro j x l g r _ b w k
  have z := psi_principal j x
  rcases principal_eq_summand (show Principal (δ+b) by rwa [← w]) with f|f
  · rw [f,← w]
    exact .collapse l g r
  exact (k.ne (f.trans w.symm)).elim

theorem C.origin (h : C α i γ) (u : i ≤ j) (a : C β j β) (e : γ = psi j β) :
    β < α ∧ C α i β := by
  refine C.recCases (P := fun z => z = psi j β → β < α ∧ C α i β) h ?_ ?_ ?_ e
  · rintro z l rfl
    rcases u.lt_or_eq with s|rfl
    · exact ((l.trans_le (le_psi _ _)).not_ge (psi_level s β β).le).elim
    exact (l.not_ge (le_psi _ _)).elim
  · intro x y _ _ ix iy w
    have p := psi_principal j β
    rw [← w] at p
    rcases principal_eq_summand p with f|f
    · exact ix (f.trans w)
    exact iy (f.trans w)
  intro k x l g r _ w
  obtain ⟨rfl,rfl⟩ := psi_unique r a w
  exact ⟨l,g⟩

theorem C.first (h : C α i (val (node j a t))) (n : OT (node j a t)) (l : i ≤ j) :
    val a < α ∧ C α i (val a) :=
  (h.head (η := val t) rfl (psi_principal _ _) (val_tail_lt n)).origin l (secure_head n) rfl

theorem C.hit_lt (h : C α i (val a)) (n : OT a) (w : Hit i a b) : val b < α := by
  induction w with
  | root l => exact (h.first n l).1
  | down l _ ih => exact ih (h.first n l).2 n.args
  | next _ ih => exact ih (h.suffix rfl) n.rest

theorem membership_iff (n : OT a) :
    C α i (val a) ↔ ∀ ⦃b⦄, Hit i a b → val b < α :=
  ⟨fun h _ g => h.hit_lt n g,fun g => (coherent n).1.build g⟩

theorem clear_iff (n : OT a) : Clear i a ↔ C (val a) i (val a) := by
  rw [membership_iff n]
  exact ⟨fun h _ w => val_strict (w.norm n) n (h w),
    fun h _ w => (val_lt_iff (w.norm n) n).mp (h w)⟩

#print axioms clear_iff
end
end SCG.Buchholz
