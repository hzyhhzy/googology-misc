import FreeForkSeed
/-! Invariants for first-row intervals in all descendants of a fork. -/
namespace BM.Table.Free.Fork
set_option autoImplicit false
variable {P Q : Table 3} {i j x y z k : Nat}

def Fenced (P : Table 3) (x i : Nat) : Prop :=
  ∀ ⦃j⦄, x < j → j < i → 0 < P.p j 1 → x ≤ P.p j 1

def Leaves (P : Table 3) (x i : Nat) : Prop :=
  ∀ ⦃j⦄, x ≤ j → j < i → 0 < P.p j 3

structure Local (P : Table 3) (i : Nat) : Prop where
  base : P.p (P.p i 3) 3 = 0
  high : P.p i 3 ≤ P.p i 2
  order : 0 < P.p i 1 → P.p i 2 ≤ P.p i 1
  low : Fenced P (P.p i 1) i
  mid : Fenced P (P.p i 2) i
  top : Fenced P (P.p i 3) i
  run : 0 < P.p i 1 → Leaves P (P.p i 1) i

def Forest (P : Table 3) : Prop := ∀ ⦃i⦄, i ≤ P.n → Local P i

theorem Local.restrict (a : Local P i)
    (e : ∀ ⦃j⦄, j ≤ i → ∀ r, Q.p j r = P.p j r) : Local Q i := by
  have h := e (Nat.le_refl i)
  constructor
  · rw [h,e (P.le _ _),a.base]
  · rw [h,h]; exact a.high
  · rw [h,h]; exact a.order
  · rw [h]; intro j l u; rw [e (Nat.le_of_lt u)]; exact a.low l u
  · rw [h]; intro j l u; rw [e (Nat.le_of_lt u)]; exact a.mid l u
  · rw [h]; intro j l u; rw [e (Nat.le_of_lt u)]; exact a.top l u
  · rw [h]; intro pos j l u; rw [e (Nat.le_of_lt u)]; exact a.run pos l u

theorem Forest.drop (a : Forest P) : Forest P.drop := by
  intro i hi
  rw [drop_n] at hi
  by_cases h : i < P.n
  · exact (a (Nat.le_of_lt h)).restrict (fun _ v => drop_p (Nat.lt_of_le_of_lt v h))
  have z : i = 0 := by omega
  subst i
  constructor <;> simp [Fenced]

theorem Fenced.old (e : Fenced P x P.n) : Fenced P.turn x P.n := by
  intro j hj hn
  rw [turn_old hn]; exact e hj hn

section
variable (a : Forest P) (l : P.Live)
include a l

theorem Forest.rootSpan : Fenced P P.root P.n := by
  have b := a (Nat.le_refl _)
  have x : 0 < P.top := l
  have u := P.top_le
  rw [l.root_eq]
  rcases (show P.top=1 ∨ P.top=2 ∨ P.top=3 by omega) with h|h|h
  · rw [h];exact b.low
  · rw [h];exact b.mid
  rw [h];exact b.top

theorem Forest.rootFirst (h : 0 < P.p P.n 1) : P.root ≤ P.p P.n 1 := by
  have b := a (Nat.le_refl _)
  have x : 0 < P.top := l
  have u := P.top_le
  rw [l.root_eq]
  rcases (show P.top=1 ∨ P.top=2 ∨ P.top=3 by omega) with t|t|t
  · rw [t];exact Nat.le_refl _
  · rw [t];exact b.order h
  rw [t];exact Nat.le_trans b.high (b.order h)

theorem Forest.extend (v : x < P.root) (f : Fenced P x P.root)
    (atRoot : 0 < P.p P.root 1 → x ≤ P.p P.root 1) : Fenced P.turn x P.n := by
  intro j h e
  rw [turn_old e]
  rcases Nat.lt_trichotomy j P.root with t|t|t
  · exact f h t
  · rw [t]; exact atRoot
  exact fun z => Nat.le_trans (Nat.le_of_lt v) (a.rootSpan l t e z)

theorem Forest.seam : Local P.turn P.n := by
  have low (r : Nat) : P.p P.root r < P.n := Nat.lt_trans (P.lt l.pos r) l.lt
  have pre := a (Nat.le_of_lt l.lt)
  have endp := a (Nat.le_refl _)
  have lim := P.top_le
  have pos : 0 < P.top := l
  have z : P.turn.p P.n 3 = P.p P.root 3 := by
    rw [l.turn_seam,BM.Table.seam,if_neg (by omega)]
  have g : P.turn.p P.n 2 = if P.top=3 then P.p P.n 2 else P.p P.root 2 := by
    rw [l.turn_seam,BM.Table.seam]
    split <;> split <;> first | rfl | omega
  have f : P.turn.p P.n 1 = if P.top=1 then P.p P.root 1 else P.p P.n 1 := by
    rw [l.turn_seam,BM.Table.seam]
    split <;> split <;> first | rfl | omega
  constructor
  · rw [z,turn_old (low _),pre.base]
  · rw [z,g]
    split
    · next h =>
        have r := l.root_eq
        rw [h] at r
        exact Nat.le_trans (P.le _ _) (r.symm ▸ endp.high)
    exact pre.high
  · rw [f,g]
    by_cases h : P.top=1
    · rw [if_pos h, if_neg (by omega)]
      exact pre.order
    rw [if_neg h]
    intro hp
    split
    · exact endp.order hp
    exact Nat.le_trans (P.le _ _) (a.rootFirst l hp)
  · rw [f]
    split
    · exact a.extend l (P.lt l.pos _) pre.low (fun _ => Nat.le_refl _)
    exact endp.low.old
  · rw [g]
    split
    · exact endp.mid.old
    exact a.extend l (P.lt l.pos _) pre.mid pre.order
  · rw [z]
    exact a.extend l (P.lt l.pos _) pre.top (fun hp => Nat.le_trans pre.high (pre.order hp))
  rw [f]
  split
  · next t =>
      have g := l.root_eq
      rw [t] at g
      intro h j hj hn
      rw [turn_old hn]
      by_cases p : j < P.root
      · exact pre.run h hj p
      have := l.pos
      exact endp.run (by omega) (by omega) hn
  intro h j hj hn
  rw [turn_old hn]
  exact endp.run h hj hn

end

end BM.Table.Free.Fork
