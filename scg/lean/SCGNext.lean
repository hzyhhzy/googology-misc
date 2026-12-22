import SCGCompat

namespace SCG
open IsWellFounded WellFounded
noncomputable section

variable {G H : Type} {R : G → G → Prop} {S : H → H → Prop}

/-- A later graph is put at the front. All lists can serve as states. -/
def Next (R : G → G → Prop) (t s : List G) : Prop :=
  ∃ x, t = x :: s ∧ ∀ y ∈ s, ¬ R y x

def mot (R : G → G → Prop) [IsWellFounded _ (Next R)] : Ordinal.{0} :=
  rank (Next R) []

theorem map_rank_le {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    [IsWellFounded _ r] [IsWellFounded _ s] (f : A → B)
    (step : ∀ {b a}, r b a → s (f b) (f a)) (x : A) :
    rank r x ≤ rank s (f x) := by
  induction x using (IsWellFounded.wf (r := r)).induction with
  | h x ih =>
    rw [rank_eq r x]
    apply Ordinal.iSup_le
    intro b
    exact Order.succ_le_iff.mpr
      ((ih b.val b.property).trans_lt (rank_lt_of_rel (step b.property)))

theorem reflects_mot [IsWellFounded _ (Next R)] [IsWellFounded _ (Next S)]
    (f : G → H) (refl : ∀ x y, S (f x) (f y) → R x y) : mot R ≤ mot S := by
  refine map_rank_le (r := Next R) (s := Next S) (List.map f) ?_ []
  rintro t a ⟨x,rfl,h⟩
  refine ⟨f x, rfl, ?_⟩
  intro y hy hxy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact h z hz (refl z x hxy)


end
end SCG
