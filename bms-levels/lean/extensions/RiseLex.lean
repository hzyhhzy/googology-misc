import RiseRank
/-! A column comparison is preserved when the two recursive searches
follow the same path, including paths which change their anchor. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


def Dom (a k : Nat) (F G : Nat → Nat) :=
  ∀ r, 0 < r → (∀ j, 0 < j → j < r → G j = move a k (F j)) → G r ≤ move a k (F r)

namespace Dom

theorem push (w : Dom a k T.get U₀.get) (hu : a ≤ u) (b : Nat) :
    Dom a k (T.push u b).get (U₀.push (u+k) b).get := by
  intro r hr h
  by_cases f : r ≤ b
  · rw [T.front hr f,U₀.front hr f,move_ge hu]
    exact Nat.le_refl _
  rw [T.back (by omega : b < r),U₀.back (by omega : b < r)]
  apply w _ (by omega)
  intro j hj hj'
  have z := h (b+j) (by omega) (by omega)
  rw [T.back (by omega : b < b+j),U₀.back (by omega : b < b+j),Nat.add_sub_cancel_left] at z
  exact z

theorem run (ha : 0 < a) (hu : a ≤ u) (k b : Nat) :
    Dom a k (Tail.run u b).get (Tail.run (u+k) b).get := by
  intro r hr _
  rw [Tail.run_get _ _ hr,Tail.run_get _ _ hr]
  split
  · rw [move_ge hu];exact Nat.le_refl _
  rw [move_lt ha];exact Nat.le_refl _

theorem col (w : Dom a k T.get U₀.get) (ha : 0 < a) (hu : a ≤ u) (S : Spine)
    (s p i : Nat) : Dom a k (S.col s p u T i) (S.col s p (u+k) U₀ i) := by
  induction S generalizing u T U₀ s p i with
  | tip d b =>
    intro r hr prev
    by_cases e : i = 1
    · rw [Spine.col,Spine.col,if_pos e,if_pos e]
      split
      · rw [move_ge hu];exact Nat.le_refl _
      rw [move_lt ha];exact Nat.le_refl _
    simp only [Spine.col,if_neg e,show u+k+1=u+1+k by omega] at prev ⊢
    exact w.push (by omega : a ≤ u+1) b _ hr prev
  | more d b S ih =>
    by_cases e : branch s p b
    · rcases Nat.lt_trichotomy i (S.width (s+b) b) with f|f|f
      · intro r hr prev
        simp only [Spine.col,if_pos e,if_pos f] at prev ⊢
        exact ih (run ha hu k (leftCount s b)) hu (s+b) b i _ hr prev
      · subst i
        intro r hr _
        simp only [Spine.col,if_pos e,Nat.lt_irrefl,↓reduceIte]
        split
        · rw [move_ge hu];exact Nat.le_refl _
        rw [move_lt ha];exact Nat.le_refl _
      intro r hr prev
      have eq : u+k+S.width (s+b) b = u+S.width (s+b) b+k := by omega
      simp only [Spine.col,if_pos e,if_neg (Nat.not_lt.mpr (Nat.le_of_lt f)),
        if_neg (Nat.ne_of_gt f),eq] at prev ⊢
      exact ih (w.push (by omega : a ≤ u+S.width (s+b) b) b) (by omega) (s+b) b
        (i-S.width (s+b) b) _ hr prev
    intro r hr prev
    simp only [Spine.col,if_neg e] at prev ⊢
    exact ih (w.push hu b) hu (s+b) b i _ hr prev

theorem fork (hk : 0 < k) (le : ∀ i, T.get i ≤ a) (syn : Tail.Sync a s p T)
    (b : Nat) :
    Dom a k (Tail.run a (leftCount s b)).get (T.push (a+k) b).get := by
  intro r hr prev
  rw [Tail.run_get _ _ hr,leftCount]
  by_cases f : r ≤ b
  · rw [T.front hr f]
    rw [if_pos (by split <;> omega : r ≤ if s=0 then b else b+1),move_self]
    exact Nat.le_refl _
  rw [T.back (by omega : b < r)]
  by_cases z : s = 0
  · rw [T.zero (.inr (by have := syn.empty.mp z;omega))];omega
  have eq : move a k a = a+k := move_self _ _
  have ht := le (r-b)
  rw [if_neg z]
  by_cases l : r ≤ b+1
  · rw [if_pos l,eq];omega
  have t := prev (b+1) (by omega) (by omega)
  rw [Tail.run_get _ _ (Nat.succ_pos _),T.back (Nat.lt_succ_self _),leftCount,if_neg z,
    if_pos (Nat.le_refl _),eq] at t
  have := le 1
  rw [show b.succ-b=1 by omega] at t;omega

end Dom
end BM.Table.Rise
