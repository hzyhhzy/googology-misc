import RiseRestore
/-! A table realizes the random-access output on the indicated interval. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


structure Out (P : Table h) (a s p : Nat) (S : Spine) (T : Tail) : Prop where
  le : a+S.width s p-1 ≤ P.n
  cells : ∀ ⦃i r⦄, 0 < i → i < S.width s p → 0 < r →
    P.p (a+i) r = S.col s p a T i r

namespace Out

theorem fixed (w : Out P a s p S T) (le : a+S.width s p-1 ≤ Q.n)
    (eq : ∀ ⦃i⦄, i ≤ a+S.width s p-1 → ∀ r, Q.p i r = P.p i r) :
    Out Q a s p S T := by
  refine ⟨le,?_⟩
  intro i r hi hi' hr
  rw [eq (by omega : a+i ≤ a+S.width s p-1),w.cells hi hi' hr]

theorem stay (e : ¬branch s p b) :
    Out P a s p (.more d b S) T ↔ Out P a (s+b) b S (T.push a b) := by
  have n := Spine.one (d := d) e S
  constructor
  · intro w
    refine ⟨by rw [←n];exact w.le,?_⟩
    intro i r hi hi' hr
    rw [w.cells hi (by rw [n];exact hi') hr,Spine.col,if_neg e]
  intro w
  refine ⟨by rw [n];exact w.le,?_⟩
  intro i r hi hi' hr
  rw [n] at hi'
  rw [w.cells hi hi' hr,Spine.col,if_neg e]

theorem fork (e : branch s p b) :
    Out P a s p (.more d b S) T ↔
    Out P a (s+b) b S (.run a (leftCount s b)) ∧
    Head P (a+S.width (s+b) b) a d ∧
    Out P (a+S.width (s+b) b) (s+b) b S (T.push (a+S.width (s+b) b) b) := by
  have z := Spine.two (d := d) e S
  have u := S.wide (s+b) b
  constructor
  · intro w
    have end_le := w.le
    rw [z] at end_le
    refine ⟨⟨by omega,?_⟩,?_,⟨by omega,?_⟩⟩
    · intro i r hi hi' hr
      rw [w.cells hi (by omega) hr,Spine.col,if_pos e]
      simp only [if_pos hi']
    · intro r hr
      rw [w.cells (by omega : 0 < S.width (s+b) b) (by omega) hr,Spine.col,if_pos e]
      simp
    intro i r hi hi' hr
    rw [Nat.add_assoc,w.cells (by omega : 0 < S.width (s+b) b+i) (by omega) hr,
      Spine.col,if_pos e]
    simp [Nat.ne_of_gt hi];omega
  rintro ⟨l,mid,v⟩
  refine ⟨by have := v.le;omega,?_⟩
  intro i r hi hi' hr
  rw [Spine.col,if_pos e]
  rcases Nat.lt_trichotomy i (S.width (s+b) b) with f|f|f
  · simpa only [if_pos f] using l.cells hi f hr
  · subst i;simp [mid hr]
  have eq := v.cells (by omega : 0 < i-S.width (s+b) b) (by omega) hr
  rw [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt f)] at eq
  simpa only [if_neg (Nat.not_lt.mpr (Nat.le_of_lt f)),if_neg (Nat.ne_of_gt f)] using eq

theorem tip (w : Raw P a m (.tip d b) T) (s p : Nat) : Out P a s p (.tip d b) T := by
  refine ⟨by have := w.end_le;rw [Spine.span] at this;rw [Spine.tip_width];omega,?_⟩
  intro i r hi hi' hr
  rw [Spine.tip_width] at hi'
  rw [w.cells hi (by rw [Spine.span];omega) hr,Spine.raw,Spine.col]

theorem first (w : Out P a s p (.tip d b) T) : Head P (a+1) a d := by
  intro r hr
  rw [w.cells Nat.one_pos (by rw [Spine.tip_width];omega) hr,Spine.col,if_pos rfl]

theorem last (w : Out P a s p (.tip d b) T) (hr : 0 < r) :
    P.p (a+2) r = (T.push (a+1) b).get r := by
  rw [w.cells (by omega : 0 < 2) (by rw [Spine.tip_width];omega) hr,Spine.col,if_neg (by omega : ¬2=1)]

end Out
end BM.Table.Rise
