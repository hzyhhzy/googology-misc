import FreeReturn
/-! The address map after translating a pair of aligned controls. -/
namespace BM.Table.Free.Return
open Emb
set_option autoImplicit false
variable {h i j k a b r s t u : Nat} {A B C P Q : Table h} {f g D E : Nat → Nat}

def moveLevels (A : Table h) (D : Nat → Nat) (i : Nat) :=
  if i < A.n then D i else D (i-A.w)

theorem levelOld (D : Nat → Nat) (p : i < A.n) : moveLevels A D i = D i := if_pos p

theorem levelCopy (D : Nat → Nat) (l : A.Live) (p : A.root ≤ i) :
    moveLevels A D (i+A.w) = D i := by
  have := l.root_w
  unfold moveLevels
  rw [if_neg (by omega : ¬i+A.w < A.n),Nat.add_sub_cancel]

structure Sync (A B : Table h) (f D : Nat → Nat) : Prop extends Maps A B f D where
  head : Head f A.n
  live : A.Live
  last : f A.n = B.n
  height : A.top = B.top

namespace Sync
variable (m : Sync A B f D)
include m
local notation "F" => extendTurn A B f
local notation "T" => moveLevels A D

theorem active : B.Live := by
  rw [Live,←m.height]; exact m.live

theorem atRoot : Edge A B f D A.n A.top := by
  have p := m.live.pos
  rw [m.live.root_eq] at p
  exact m.edge (Nat.le_refl _) m.head _ m.live p

theorem root : f A.root = B.root := by
  rw [m.live.root_eq,←m.atRoot.2.2,m.last,m.height,←m.active.root_eq]

theorem start : Head f A.root := by
  rw [m.live.root_eq]; exact m.atRoot.1

theorem protectedRoot (p : D A.root < A.top) : f A.root < f (A.root+1) := by
  rw [m.live.root_eq] at p ⊢; exact m.atRoot.2.1 p

theorem endLt (p : i < A.n) : f i < B.n := by
  rw [←m.last]; exact m.lt m.head p (Nat.le_refl _)

theorem old (p : i ≤ A.n) : F i = f i := by
  rcases Nat.eq_or_lt_of_le p with rfl|t
  · unfold extendTurn
    have := m.live.root_w
    rw [if_neg (Nat.lt_irrefl _),show A.n-A.w=A.root by omega,m.root,m.active.root_w,m.last]
  exact if_pos t

theorem copy (p : A.root ≤ i) : F (i+A.w) = f i+B.w := by
  have := m.live.root_w
  unfold extendTurn
  rw [if_neg (by omega : ¬i+A.w < A.n),Nat.add_sub_cancel]

theorem oldHead (p : i ≤ A.n) : Head F i ↔ Head f i := by
  unfold Head; rw [m.old p,m.old (by omega : i-1 ≤ A.n)]

theorem newHead (p : A.root ≤ i) : Head F (i+A.w) ↔ Head f i := by
  rcases Nat.eq_or_lt_of_le p with rfl|t
  · rw [m.live.root_w,m.oldHead (Nat.le_refl _)]
    exact iff_of_true m.head m.start
  unfold Head
  rw [show i+A.w-1 = i-1+A.w by omega,m.copy (by omega : A.root ≤ i-1),m.copy (by omega : A.root ≤ i)]
  omega

theorem shift (p : i ≤ A.n) : F (move A.root A.w i) = move B.root B.w (f i) := by
  have lt := m.live.lt
  by_cases l : i < A.root
  · have d := m.lt m.start l (Nat.le_of_lt lt)
    rw [m.root] at d
    rw [move_lt l,m.old p,move_lt d]
  have u := m.mono (by omega : A.root ≤ i) p
  rw [m.root] at u
  rw [move_ge (by omega : A.root ≤ i),m.copy (by omega),move_ge u]

theorem monoTurn (p : i ≤ j) (q : j ≤ A.turn.n) : F i ≤ F j := by
  have := m.live.root_w
  rw [turn_n] at q
  by_cases a : j ≤ A.n
  · rw [m.old a,m.old (Nat.le_trans p a)]; exact m.mono p a
  have x : F j = f (j-A.w)+B.w := if_neg (by omega)
  rw [x]
  by_cases b : i < A.n
  · rw [m.old (Nat.le_of_lt b)]
    have v := m.mono (by omega : A.root ≤ j-A.w) (by omega)
    have y := m.endLt b
    rw [m.root] at v
    have := m.active.root_w
    omega
  have u : F i = f (i-A.w)+B.w := if_neg b
  rw [u]
  exact Nat.add_le_add_right (m.mono (by omega) (by omega)) _

theorem endTurn : F A.turn.n = B.turn.n := by
  rw [turn_n,turn_n,m.copy (Nat.le_of_lt m.live.lt),m.last]

theorem endHead : Head F A.turn.n := by
  rw [turn_n]; exact (m.newHead (Nat.le_of_lt m.live.lt)).mpr m.head

theorem shifted (lt : i < A.n) (v : Head f i)
    (p : D i < r → f i < f (i+1)) :
    Head F (move A.root A.w i) ∧
      (T (move A.root A.w i) < r → F (move A.root A.w i) < F (move A.root A.w i + 1)) := by
  by_cases x : i < A.root
  · rw [move_lt x,levelOld D lt,m.oldHead (Nat.le_of_lt lt),m.old (Nat.le_of_lt lt),m.old (by omega : i+1 ≤ A.n)]
    exact ⟨v,p⟩
  have d : A.root ≤ i := by omega
  rw [move_ge d,levelCopy D m.live d,m.newHead d,show i+A.w+1=i+1+A.w by omega,
    m.copy d,m.copy (by omega : A.root ≤ i+1)]
  exact ⟨v,fun e => Nat.add_lt_add_right (p e) _⟩

end Sync
end BM.Table.Free.Return
