import TowerDepth
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

/-- Absolute addresses and numerical levels of one two-row column. -/
structure Cell where
  low : Nat
  high : Nat
  first : Nat
  second : Nat
  deriving DecidableEq, Repr

def low (a d : Nat) : Cell := ⟨a,0,d,0⟩
def high (a d : Nat) : Cell := ⟨a,a,d,1⟩

/-- An embedded copy starts at column off+1, attached by its low edge to a.
Its root has first-row level d. The local column number is one-based. -/
def view (P : Table 2) (off a d i : Nat) : Cell :=
  ⟨if i=1 then a else move 1 off (P.p i 1), move 1 off (P.p i 2),
    P.depth i 1+d, P.depth i 2⟩

theorem root (P : Table 2) (off a d : Nat) : view P off a d 1=low a d := by
  simp [view,low,lone,move_zero]

theorem standalone (P : Table 2) (i : Nat) :
    view P 0 0 0 i = ⟨P.p i 1,P.p i 2,P.depth i 1,P.depth i 2⟩ := by
  by_cases e : i=1
  · simp [e,root,low,lone,depth_zero (lone P _)]
  simp [view,e,move]

theorem left (off a d x : Nat) (h : i ≤ D.n) :
    view (glue D P x) off a d i=view D off a d i := by
  have w := before D P x
  simp only [view,← w.eq h,← w.depth h]

theorem right (p : Tree P) (hx : 0<x) (le : x≤D.n) (hi : 0<i) (hi' : i≤P.n)
    (off a d : Nat) :
    view (glue D P x) off a d (D.n+i) =
    view P (off+D.n) (off+x) (d+D.depth x 1+1) i := by
  have s := glue_depth p hx le hi hi' Nat.one_pos
  have t := glue_depth p hx le hi hi' (by decide : 0<2)
  simp only [if_true,if_neg (by decide : (2:Nat)≠1),Nat.add_zero] at s t
  have e : D.n+i≠1 := by omega
  simp only [view,if_neg e,s,t]
  by_cases one : i=1
  · subst i
    rw [start le p.pos Nat.one_pos,start le p.pos (by decide : 0<2),lone P 2]
    simp only [if_true,if_neg (by decide : (2:Nat)≠1),move_ge hx,move_zero,Cell.mk.injEq]
    exact ⟨by omega,trivial,by omega,trivial⟩
  rw [part D P x (by omega : 1<i) hi',part D P x (by omega : 1<i) hi',
    stack,stack,if_neg one,Cell.mk.injEq]
  exact ⟨rfl,rfl,by omega,rfl⟩

end BM.Table.Tower
