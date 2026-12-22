import GM.Exact

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

namespace Maximum
open Buchholz Upper Ordinal
open scoped Ordinal
variable {X : Type} {R : X → X → Prop} {a b c d : O}

/-- An ordered list of graph witnesses, indexed below the ordinal a.
Only order reflection is imposed. -/
def Copy (R : X → X → Prop) (a : O) (f : O → X) :=
  ∀ ⦃i j⦄, i < a → j < a → R (f i) (f j) → i ≤ j

theorem short_copy (h : SliceRealization R) (x : X) (l : a < candidate) :
    ∃ f, Copy R a f := by
  have : ∃ n, a < sliceOrdinal n := by
    by_contra! u
    exact l.not_ge (slices_psi.ge.trans (Ordinal.iSup_le u))
  obtain ⟨n,t⟩ := this
  obtain ⟨g,r⟩ := h n
  let y (i : O) (v : i < a) : Slice n :=
    (typein_surj (sliceLT n) (v.trans t)).choose
  have eq (i : O) (v : i < a) : typein (sliceLT n) (y i v) = i :=
    (typein_surj (sliceLT n) (v.trans t)).choose_spec
  refine ⟨fun i => if v : i < a then g (y i v) else x,?_⟩
  intro i j vi vj u
  simp only [dite_eq_left vi,dite_eq_left vj] at u
  apply le_of_not_gt
  intro m
  have k : sliceLT n (y j vj) (y i vi) :=
    (typein_lt_typein _).mp (by rwa [eq,eq])
  exact (r _ _ u).not_gt k

theorem mul_closed : IsPrincipal (· * ·) candidate := by
  simpa only [candidate_epsilon] using isPrincipal_mul_omega0_opow_opow candidate

theorem next_closed (l : a < candidate) : a+1 < candidate := by
  exact psi_principal ↑(0:ℕ) (Λ * (Ω₃ + 1)) l
    (one_lt_omega0.trans_le (by simpa only [opow_one,candidate] using
      (show ω ^ (1 : O) ≤ candidate from (opow_le_opow_right omega0_pos
        (Order.one_le_iff_pos.mpr (psi_pos _ _))).trans candidate_epsilon.le)))

variable [WellFounded (Next R)]

theorem Copy.rank_le {f : O → X} (h : Copy R a f) (s : List X)
    (u : ∀ i < a, ∀ y ∈ s, ¬R y (f i)) : a ≤ WellFounded.rank (Next R) s := by
  induction a using (wellFounded_lt (α := O)).induction generalizing s with
  | h a ih =>
    apply le_of_not_gt
    intro q
    let i := WellFounded.rank (Next R) s
    have st : Next R (f i :: s) s := ⟨_,rfl,u _ q⟩
    apply (WellFounded.rank_lt_of_rel st).not_ge
    refine ih i q (fun _ _ l m => h (l.trans q) (m.trans q)) _ ?_
    intro k v y e
    rcases List.mem_cons.mp e with rfl | m
    · exact fun g => v.not_ge (h q (v.trans q) g)
    exact u _ (v.trans q) y m

#print axioms short_copy
#print axioms Copy.rank_le

end Maximum

end
end SCG.GMT
