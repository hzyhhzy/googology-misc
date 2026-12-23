import FreeForkForestTurn

/-! The middle chain skips low parents, and the low intervals contain
no missing first parent in their interior. -/
namespace BM.Table.Free.Fork
set_option autoImplicit false
variable {P Q : Table 3} {i j x y k : Nat}

structure Link (P : Table 3) (i : Nat) : Prop where
  high : Chain P 2 (P.p i 2) (P.p i 3)
  skip : 0 < P.p i 1 → Chain P 2 (P.p i 1) (P.p i 2)
  fill : 0 < P.p i 1 → ∀ ⦃j⦄, P.p i 1 < j → j < i → 0 < P.p j 1

structure Links (P : Table 3) : Prop where
  forest : Forest P
  atCol : ∀ ⦃i⦄, i ≤ P.n → Link P i

theorem Link.restrict (a : Link P i)
    (e : ∀ ⦃j⦄, j ≤ i → ∀ r, Q.p j r = P.p j r) : Link Q i := by
  have h := e (Nat.le_refl i)
  constructor
  · rw [h,h]
    exact a.high.same fun _ _ t => e (Nat.le_trans t (P.le _ _)) _
  · rw [h,h]
    exact fun p => (a.skip p).same fun _ _ t => e (Nat.le_trans t (P.le _ _)) _
  rw [h]; intro pos j l u; rw [e (Nat.le_of_lt u)]; exact a.fill pos l u

theorem Links.drop (a : Links P) : Links P.drop := by
  refine ⟨a.forest.drop,?_⟩
  intro i hi
  rw [drop_n] at hi
  by_cases h : i < P.n
  · exact (a.atCol (Nat.le_of_lt h)).restrict (fun _ v => drop_p (Nat.lt_of_le_of_lt v h))
  have z : i = 0 := by omega
  subst i
  constructor
  · simp <;> exact .refl _
  · simp
  simp

section
variable (a : Links P) (l : P.Live)
include a l

theorem Links.return_middle : Chain P.turn 2 P.n (P.p P.root 2) := by
  apply Chain.step
  rw [l.turn_seam,BM.Table.seam]
  split
  · next t =>
    have m := P.top_le
    have e := l.root_eq
    rw [show P.top=3 by omega] at e
    have c := (a.atCol (Nat.le_refl _)).high
    rw [←e] at c
    exact (c.trans (Chain.one P 2 P.root)).turn_old (P.lt l.npos _)
  exact .refl _

theorem Links.middle_move (c : Chain P 2 x y) (hx : x ≤ P.n) :
    Chain P.turn 2 (move P.root P.w x) (move P.root P.w y) := by
  apply c.map
  intro i _ si
  rcases Nat.lt_trichotomy i P.root with h|h|h
  · rw [move_lt h,move_lt (Nat.lt_of_le_of_lt (P.le _ _) h)]
    exact (Chain.one P 2 i).turn_old (Nat.lt_trans h l.lt)
  · subst i
    rw [move_self,l.root_w,move_lt (P.lt l.pos _)]
    exact a.return_middle l
  rw [move_ge (Nat.le_of_lt h)]
  apply Chain.step
  rw [l.turn_copy h (Nat.le_trans si hx)]
  exact .refl _

theorem Links.seam : Link P.turn P.n := by
  have pre := a.atCol (Nat.le_of_lt l.lt)
  have endp := a.atCol (Nat.le_refl _)
  have lim := P.top_le
  have pos : 0 < P.top := l
  have old (r : Nat) : P.p P.root r < P.n := Nat.lt_trans (P.lt l.pos _) l.lt
  have z : P.turn.p P.n 3 = P.p P.root 3 := by
    rw [l.turn_seam,BM.Table.seam,if_neg (by omega)]
  have g : P.turn.p P.n 2 = if P.top=3 then P.p P.n 2 else P.p P.root 2 := by
    rw [l.turn_seam,BM.Table.seam]
    split <;> split <;> first | rfl | omega
  have f : P.turn.p P.n 1 = if P.top=1 then P.p P.root 1 else P.p P.n 1 := by
    rw [l.turn_seam,BM.Table.seam]
    split <;> split <;> first | rfl | omega
  constructor
  · rw [z,g]
    split
    · next t =>
      have e := l.root_eq
      rw [t] at e
      rw [e,(a.forest (Nat.le_refl _)).base]
      exact Chain.zero _ _ _
    exact pre.high.turn_old (old _)
  · rw [f,g]
    by_cases h : P.top=1
    · rw [if_pos h,if_neg (by omega)]
      exact fun hp => (pre.skip hp).turn_old (old _)
    rw [if_neg h]
    intro hp
    split
    · exact (endp.skip hp).turn_old (P.lt l.npos _)
    · next t =>
      have e := l.root_eq
      rw [show P.top=2 by omega] at e
      rw [e]
      exact ((endp.skip hp).trans (Chain.one P 2 _)).turn_old (P.lt l.npos _)
  rw [f]
  split
  · next t =>
    have g := l.root_eq
    rw [t] at g
    intro h j hj hn
    rw [turn_old hn]
    rcases Nat.lt_trichotomy j P.root with u|u|u
    · exact pre.fill h hj u
    · rw [u];exact h
    have := l.pos
    exact endp.fill (by omega) (by omega) hn
  intro h j hj hn
  rw [turn_old hn]
  exact endp.fill h hj hn

end
end BM.Table.Free.Fork
