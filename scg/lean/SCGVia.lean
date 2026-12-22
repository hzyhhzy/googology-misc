import SCGThree

namespace SCG.F
open Three
variable {x y z a b t u : F} {i j k : Idx} {p q : ℕ}
/-- Visibility with the last sibling list possibly restricted to a prefix.
This lets us copy leading colour blocks without copying their finite tail. -/
def Via (i : Idx) (x y : F) :=
  ∀ ⦃j a t⦄, Seen i y (node j a t) → ∃ u, t ≤ u ∧ Seen i x (node j a u)

theorem Seen.append (w : Seen i x (node j a t)) (z : F) :
    ∃ u, t ≤ u ∧ Seen i (x ++ z) (node j a u) := by
  induction x with
  | nil => cases w
  | node k b y _ ih =>
    cases w with
    | root l => exact ⟨_,le_cat,.root l⟩
    | down e g => exact ⟨_,le_rfl,.down e g⟩
    | next g =>
      obtain ⟨v,h,m⟩ := ih g
      exact ⟨v,h,.next m⟩

theorem Seen.via (h : Seen i x y) : Via i x y :=
  fun _ _ _ g => ⟨_,le_rfl,h.trans g⟩

namespace Via
theorem refl (i : Idx) (x : F) : Via i x x := fun _ _ _ m => ⟨_,le_rfl,m⟩

theorem trans (h : Via i x y) (k : Via i y z) : Via i x z := by
  intro j a t z
  obtain ⟨u,g,m⟩ := k z
  obtain ⟨v,b,n⟩ := h m
  exact ⟨_,g.trans b,n⟩

theorem high (i j : Idx) (x : F) : Via i x (F.high j x) := by
  intro _ _ _ w
  have h := w.append (low j x)
  rwa [high_low] at h

theorem low (i j : Idx) (x : F) : Via i x (F.low j x) := by
  intro k a t w
  have lift {x z : F} (u : Seen i x (node k a t)) : Seen i (z ++ x) (node k a t) := by
    induction z with
    | nil => exact u
    | node _ _ _ _ h => exact .next h
  have g := lift (z := F.high j x) w
  rw [high_low] at g
  exact ⟨_,le_rfl,g⟩

theorem down (l : i ≤ j) : Via i (node j a t) a :=
  fun _ _ _ w => ⟨_,le_rfl,.down l w⟩

theorem next : Via i (node j a t) t := fun _ _ _ w => ⟨_,le_rfl,.next w⟩
theorem nil : Via i x F.nil := by intro _ _ _ e; cases e

theorem le (h : Via i x (node i a t)) (g : Physical x) : node i a t ≤ x := by
  obtain ⟨u,k,z⟩ := h (.root le_rfl)
  exact (node_le_node_same.mpr k).trans (z.le g)

#print axioms le
end Via

end SCG.F
