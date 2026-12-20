import RiseSeed
/-! Closed forms for the rows of the unexpanded chain. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


namespace Spine

def atDepth : Spine → Nat → Nat
| .tip d _, _ => d
| .more d _ S, i => if i = 1 then d else S.atDepth (i-1)

theorem level (l : S.Legal h) (hi : 0 < i) :
    S.depth ≤ S.atDepth i ∧ S.atDepth i ≤ h := by
  induction S generalizing i with
  | tip => exact ⟨Nat.le_refl _,l.depth_le⟩
  | more _ _ _ ih =>
    rw [atDepth]
    split
    · exact ⟨Nat.le_refl _,l.depth_le⟩
    have q := ih l.2.2 (by omega : 0 < i-1)
    exact ⟨Nat.le_trans (Nat.le_of_lt l.2.1) q.1,q.2⟩

theorem raw_head (S : Spine) (a : Nat) (T : Tail) (hi : 0 < i) (hi' : i < S.span)
    (r : Nat) : S.raw a T i r = if r ≤ S.atDepth i then a+i-1 else 0 := by
  induction S generalizing a T i with
  | tip =>
    rw [span] at hi'
    rw [show i = 1 by omega,raw,atDepth,if_pos rfl,Nat.add_sub_cancel]
  | more _ _ _ ih =>
    rw [span] at hi'
    rw [raw,atDepth]
    by_cases he : i = 1
    · simp [he]
    rw [if_neg he,if_neg he,ih _ _ (by omega) (by omega)]
    congr 1
    omega

@[simp] theorem at_one (S : Spine) : S.atDepth 1 = S.depth := by
  cases S <;> simp [atDepth,depth]

theorem raw_last (S : Spine) (a : Nat) (T : Tail) (r : Nat) :
    S.raw a T S.span r = (S.leaf a T).get r := by
  induction S generalizing a T with
  | tip => rfl
  | more _ _ S ih =>
    have := S.span_le
    rw [span,raw,if_neg (by omega : ¬S.span+1 = 1),Nat.add_sub_cancel,leaf,ih]

@[simp] theorem leaf_len (S : Spine) (a : Nat) (T : Tail) :
    (S.leaf a T).len = S.mass + T.len := by
  induction S generalizing a T with
  | tip => rfl
  | more _ _ _ ih =>
    rw [leaf,ih,Tail.len_push,mass,Nat.add_assoc]

theorem leaf_back (S : Spine) (a : Nat) (T : Tail) (hr : S.mass < r) :
    (S.leaf a T).get r = T.get (r-S.mass) := by
  induction S generalizing a T with
  | tip =>
    rw [leaf,mass];exact T.back hr
  | more _ _ _ ih =>
    rw [mass] at hr
    rw [leaf,ih _ _ (by omega),T.back (by omega),mass,Nat.sub_sub]

theorem leaf_range (S : Spine) (a : Nat) (T : Tail) (hr : 0 < r) (hs : r ≤ S.mass) :
    a < (S.leaf a T).get r ∧ (S.leaf a T).get r < a+S.span := by
  induction S generalizing a T with
  | tip =>
    rw [mass] at hs
    rw [leaf,T.front hr hs,span];omega
  | more d b S ih =>
    rw [mass] at hs
    rw [leaf,span]
    by_cases e : S.mass < r
    · rw [S.leaf_back _ _ e,T.front (by omega) (by omega)]
      have := S.span_le;omega
    have := ih (a+1) (T.push (a+1) b) (by omega);omega

theorem leaf_up (S : Spine) (a k : Nat) (T U₀ : Tail)
    (hr : 0 < r) (hs : r ≤ S.mass) :
    (S.leaf (a+k) T).get r = (S.leaf a U₀).get r + k := by
  induction S generalizing a T U₀ with
  | tip =>
    rw [mass] at hs
    rw [leaf,leaf,T.front hr hs,U₀.front hr hs];omega
  | more d b S ih =>
    rw [mass] at hs
    rw [leaf,leaf]
    by_cases e : S.mass < r
    · rw [S.leaf_back _ _ e,S.leaf_back _ _ e,T.front (by omega) (by omega),
        U₀.front (by omega) (by omega)];omega
    rw [show a+k+1=a+1+k by omega,ih _ _ _ (by omega)]

theorem leaf_first (l : S.Legal h) (a : Nat) (T : Tail) :
    (S.leaf a T).get 1 = a+S.span-1 := by
  induction S generalizing a T with
  | tip =>
    rw [leaf,T.front Nat.one_pos l.2.2,span];omega
  | more _ _ _ ih =>
    rw [leaf,ih l.2.2,span];omega

theorem raw_lt (S : Spine) (a : Nat) (T : Tail)
    (le : ∀ j, T.get j ≤ a) (hi : 0 < i) (hi' : i ≤ S.span)
    (hr : 0 < r) : S.raw a T i r < a+i := by
  rcases Nat.eq_or_lt_of_le hi' with e|e
  · subst i
    rw [raw_last]
    by_cases ht : S.mass < r
    · rw [S.leaf_back _ _ ht];exact Nat.lt_of_le_of_lt (le _) (by omega)
    exact (S.leaf_range _ _ hr (by omega)).2
  rw [S.raw_head a T hi e]
  split <;> omega

end Spine
end BM.Table.Rise
