import RiseChildren
/-! The intrinsic order checks for a nonleaf and a terminal leaf. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


def Axis (P : Table h) (a m : Nat) :=
  ∀ ⦃x r⦄, 0 < x → Chain P 1 a x → 0 < r → r ≤ m → P.p x r = P.p x 1

theorem Axis.add (w : Axis P a m) (e : Head P v a d) (hd : 0 < d) (hu : m ≤ d) :
    Axis P v m := by
  intro x r hx c hr hm
  by_cases f : x = v
  · subst x;rw [e.low hr (Nat.le_trans hm hu),e.low Nat.one_pos hd]
  have t := c.next (Ne.symm f)
  rw [e.low Nat.one_pos hd] at t
  exact w hx t hr hm

theorem Head.order (e : Head P v a d) (ha : 0 < a) (hd : 0 < d) (hu : P.control a < d)
    (earlier : ∀ ⦃i j⦄, a < i → i < v → P.p i 1 = a → 0 < j → j ≤ d+1 → P.p i j = a)
    (rv : Rival P a v) (pair : Pair P r x v) : InOrder P r x v := by
  have ex := pair.eq
  have h1 := pair.pos
  have h2 := pair.lt
  have c := pair.path.next (Nat.ne_of_gt pair.lt)
  rcases Nat.lt_trichotomy r d with u|u|u
  · rw [e.low (Nat.succ_pos _) u] at ex
    have h3 := P.lt h1 (r+1)
    by_cases z : r = 0
    · subst r
      refine ⟨?_,?_⟩
      · intro j hj _
        by_cases f : j ≤ d
        · rw [e.low hj f,earlier (by omega : a < x) h2 ex hj (by omega)]
          exact Nat.le_refl _
        rw [e.high (by omega : d < j)];omega
      intro eq
      have t := eq (d+1) (by omega)
      rw [e.high (Nat.lt_succ_self _),earlier (by omega : a < x) h2 ex (Nat.succ_pos _)
        (Nat.le_refl _)] at t
      omega
    rw [e.low (by omega : 0 < r) (by omega)] at c
    have := c.le;omega
  · subst r
    rw [e.low hd (Nat.le_refl _)] at c
    have g : x = a := by
      by_cases f : x = a
      · exact f
      have t := c.next (Ne.symm f)
      rw [P.above_control hu] at t;have := t.le;omega
    subst x
    refine ⟨?_,fun _ => rv⟩
    intro j hj _
    rw [e.high hj];omega
  rw [e.high u] at c;have := c.le;omega

theorem Out.leafOrder (w : Out P a s p (.tip d b) T)
    (seed : Seed P a m (.tip d b) T) (ax : Axis P a m) (o : P.Ordinary)
    (br : P.p (a+3) 1 ≤ a) (pair : Pair P r x (a+2)) :
    InOrder P r x (a+2) := by
  have hx := pair.pos
  have hl := pair.lt
  have f := pair.eq
  have hm : m ≤ d := seed.height
  have hd : 0 < d := seed.legal.1
  have h1 : P.p (a+2) 1 = a+1 := by rw [w.last Nat.one_pos,T.front Nat.one_pos seed.legal.2.2]
  have h2 : 0 < r := by
    by_cases z : r=0
    · subst r
      rw [Nat.zero_add,h1] at f;have := P.lt hx 1;omega
    omega
  have path := (o.marked.mono pair.le pair.path h2).next (Nat.ne_of_gt hl)
  rw [h1] at path
  have ax' := ax.add w.first hd hm
  refine ⟨?_,?_⟩
  · intro j hj _
    by_cases le : j ≤ m
    · rw [ax' hx path (by omega : 0 < j) le]
      rw [ax' hx path (Nat.succ_pos _) (by omega)] at f
      rw [f];exact o.marked.row_le pair.le hj
    have t : b + T.len ≤ m := seed.small
    rw [w.last (by omega : 0 < j),(T.push _ _).zero (.inr (by rw [Tail.len_push];omega))]
    omega
  intro _ t ht _ st
  have u := st 1 Nat.one_pos ht
  change a+2 ≤ P.p (a+3) 1 at u
  omega

end BM.Table.Rise
