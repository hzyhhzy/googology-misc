import FreeReturnSync
/-! Ordinary visible sources remain visible after the turn. -/
namespace BM.Table.Free.Return
open Emb
set_option autoImplicit false
variable {h i j k a b r s t u : Nat} {A B C P Q : Table h} {f g D E : Nat → Nat}

namespace Sync
variable (m : Sync A B f D)
include m
local notation "F" => extendTurn A B f
local notation "T" => moveLevels A D

theorem carry (j : Nat) (q : j ≤ A.n) (v : Head f j) (hr : 0 < r)
    (x : 0 < A.turn.p i r) (d : A.turn.p i r = A.p j r)
    (e : B.turn.p (F i) r = B.p (f j) r) : Edge A.turn B.turn F T i r := by
  rw [d] at x
  have t := A.lt_of_ne (Nat.ne_of_gt x)
  obtain ⟨h,c,u⟩ := m.edge q v _ hr x
  unfold Edge
  rw [d,e,levelOld D (by omega : A.p j r < A.n),m.oldHead (by omega : A.p j r ≤ A.n),m.old (by omega : A.p j r ≤ A.n),
    m.old (by omega : A.p j r+1 ≤ A.n)]
  exact ⟨h,c,u⟩

theorem edgeTurn (hi : i ≤ A.turn.n) (v : Head F i) (hr : 0 < r)
    (x : 0 < A.turn.p i r) : Edge A.turn B.turn F T i r := by
  rcases Nat.lt_trichotomy i A.n with d|d|d
  · have q := Nat.le_of_lt d
    apply m.carry i q ((m.oldHead q).mp v) hr x (turn_old d _)
    rw [m.old q,turn_old (m.endLt d)]
  · subst i
    by_cases l : r < A.top
    · apply m.carry A.n (Nat.le_refl _) m.head hr x
      · rw [m.live.turn_seam,seam,if_pos l]
      rw [m.old (Nat.le_refl _),m.last,m.active.turn_seam,seam,←m.height,if_pos l]
    apply m.carry A.root (Nat.le_of_lt m.live.lt) m.start hr x
    · rw [m.live.turn_seam,seam,if_neg l]
    rw [m.old (Nat.le_refl _),m.last,m.active.turn_seam,seam,←m.height,if_neg l,m.root]
  have w := m.live.root_w
  rw [turn_n] at hi
  let j := i-A.w
  have q : A.root < j := by unfold j;omega
  have b : j ≤ A.n := by unfold j;omega
  have z : i = j+A.w := by unfold j;omega
  rw [z] at v x ⊢
  rw [m.live.turn_copy q b] at x
  have p : 0 < A.p j r := by
    by_cases y : A.p j r = 0
    · rw [y,move_lt m.live.pos] at x;omega
    omega
  have lt := A.lt_of_ne (Nat.ne_of_gt p)
  have l : B.root < f j := by rw [←m.root];exact m.lt ((m.newHead (Nat.le_of_lt q)).mp v) q b
  obtain ⟨h,c,y⟩ := m.edge b ((m.newHead (Nat.le_of_lt q)).mp v) _ hr p
  obtain ⟨u,t⟩ := m.shifted (by omega : A.p j r < A.n) h c
  unfold Edge
  rw [m.live.turn_copy q b,m.copy (Nat.le_of_lt q),m.active.turn_copy l (m.within b),y]
  exact ⟨u,t,(m.shift (by omega : A.p j r ≤ A.n)).symm⟩

/-- The image of an interior column before the seam still has its book
of internal edges in the old prefix. -/
theorem bodyOld (d : i < A.n) (v : ¬ Head F i) (pi : 0 < i) :
    ∃ a t, Body A.turn B.turn F T i a t := by
  have y := Nat.le_of_lt d
  obtain ⟨a,t,w⟩ := m.body pi y (fun h => v ((m.oldHead y).mpr h))
  have t1 := w.lt
  have b := m.endLt (by omega : a < A.n)
  have s := w.before
  have n : a ≤ A.n := by omega
  refine ⟨a,t,(m.oldHead n).mpr w.first,t1,?_,?_,?_,?_,w.pos,?_,?_⟩
  · rw [m.old y,m.old n,w.same]
  · rw [levelOld D (by omega : a < A.n)]; exact w.level
  · intro r hr
    rw [levelOld D (by omega : a < A.n)] at hr
    rw [turn_old (by omega : a < A.n),w.flat _ hr]
  · rw [m.old n,levelOld D (by omega : a < A.n),turn_old b,w.call]
  · rw [m.old n]; exact s
  intro r hr p
  rw [turn_old d] at p ⊢
  rw [turn_old (by omega : t+(i-a) < B.n)]
  exact w.link r hr p

end Sync
end BM.Table.Free.Return
