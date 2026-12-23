import FreeReturnEdge
/-! A call in the copied suffix can still read its entire interval.
An interval starting before the cut uses its original, unaltered cells,
even if the cut is inside it. -/
namespace BM.Table.Free.Return
open Emb
set_option autoImplicit false
variable {h i j k a b r s t u : Nat} {A B C P Q : Table h} {f g D E : Nat → Nat}

theorem copyFrom (l : P.Live) (p : P.root ≤ i) (q : i ≤ P.n)
    (e : i = P.root → P.top ≤ r) :
    P.turn.p (i+P.w) r = move P.root P.w (P.p i r) := by
  rcases Nat.eq_or_lt_of_le p with x|x
  · subst i
    rw [l.root_w,l.turn_seam,seam,if_neg (Nat.not_lt.mpr (e rfl)),move_lt (P.lt l.pos _)]
  exact l.turn_copy x q r

theorem readBlock (l : P.Live) (lo : 0 < i)
    (hi : t+i < P.n) (z : P.p (t+i) r = t+j) :
    P.turn.p (move P.root P.w t + i) r = move P.root P.w t + j := by
  by_cases p : t < P.root
  · rw [move_lt p,turn_old hi,z]
  have e : P.root ≤ t := by omega
  rw [move_ge e,show t+P.w+i=t+i+P.w by omega,l.turn_copy (by omega : P.root < t+i) (by omega),z,
    move_ge (by omega : P.root ≤ t+j)]
  omega

namespace Sync
variable (m : Sync A B f D)
include m
local notation "F" => extendTurn A B f
local notation "T" => moveLevels A D

/-- A block cannot straddle the cut. A cut at the head of a
nonsingleton preserves its chosen call and all cells above the call. -/
theorem block (w : Body A B f D i a t) (q : A.root < i) (hi : i ≤ A.n) :
    A.root ≤ a ∧ (a = A.root → A.top ≤ D a) := by
  have p := w.lt
  have b := w.same
  have y := m.mono (Nat.le_of_lt q) hi
  constructor
  · apply Nat.le_of_not_lt
    intro d
    have u := m.lt m.start (by omega : a < A.root) (Nat.le_of_lt m.live.lt)
    omega
  intro e
  apply Nat.le_of_not_lt
  intro k
  subst a
  have z := m.protectedRoot (by omega)
  have u := m.mono (by omega : A.root+1 ≤ i) hi
  omega

theorem bodyCopy (w : Body A B f D i a t) (q : A.root < i) (hi : i ≤ A.n) :
    Body A.turn B.turn F T (i+A.w) (a+A.w) (move B.root B.w t) := by
  obtain ⟨l,no⟩ := m.block w q hi
  have p := w.lt
  have x := w.pos
  have u := w.before
  have n : a ≤ A.n := by omega
  have b := m.within n
  have g : B.root ≤ f a := by rw [←m.root]; exact m.mono l n
  have z : f a = B.root → a = A.root := by
    intro h
    exact m.unique w.first m.start n (Nat.le_of_lt m.live.lt) (h.trans m.root.symm)
  have left := m.live.pos
  have e : ∀ r, D a ≤ r → B.turn.p (F (a+A.w)) r = move B.root B.w (B.p (f a) r) := by
    intro r hr
    rw [m.copy l]
    apply copyFrom m.active g b
    intro d
    rw [←m.height]
    exact Nat.le_trans (no (z d)) hr
  refine ⟨(m.newHead l).mpr w.first,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [m.copy l,m.copy (Nat.le_of_lt q),w.same]
  · rw [levelCopy D m.live l]; exact w.level
  · intro r hr
    rw [levelCopy D m.live l] at hr
    rw [copyFrom m.live l n (fun d => Nat.le_trans (no d) hr),w.flat r hr,move_lt left]
  · rw [levelCopy D m.live l,e _ (Nat.le_refl _),w.call]
  · exact Nat.lt_of_lt_of_le x (move_low _ _ _)
  · rw [m.copy l]; have := move_high B.root B.w t; omega
  intro r hr s
  rw [m.live.turn_copy q hi] at s ⊢
  have non : 0 < A.p i r := by
    by_cases y : A.p i r = 0
    · rw [y,move_lt left] at s;omega
    omega
  obtain ⟨lo,link⟩ := w.link r hr non
  rw [move_ge (Nat.le_trans l lo),show i+A.w-(a+A.w)=i-a by omega,
    show A.p i r+A.w-(a+A.w)=A.p i r-a by omega]
  exact ⟨by omega,readBlock m.active (by omega) (by omega) link⟩

theorem bodyTurn (pi : 0 < i) (hi : i ≤ A.turn.n) (v : ¬ Head F i) :
    ∃ a t, Body A.turn B.turn F T i a t := by
  by_cases d : i < A.n
  · exact m.bodyOld d v pi
  have w := m.live.root_w
  rw [turn_n] at hi
  have l : A.n < i := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt d) with x|x
    · subst i;exact False.elim (v ((m.oldHead (Nat.le_refl _)).mpr m.head))
    exact x
  let j := i-A.w
  have q : A.root < j := by unfold j;omega
  have b : j ≤ A.n := by unfold j;omega
  have z : i = j+A.w := by unfold j;omega
  rw [z,m.newHead (Nat.le_of_lt q)] at v
  obtain ⟨a,t,y⟩ := m.body (by omega : 0 < j) b v
  rw [z]
  exact ⟨_,_,m.bodyCopy y q b⟩

theorem turn : Sync A.turn B.turn F T := by
  have h : Maps A.turn B.turn F T :=
    ⟨(m.old (Nat.zero_le _)).trans m.zero,Nat.le_of_eq m.endTurn,m.monoTurn,
      fun p v _ hr u => m.edgeTurn p v hr u,fun p q v => m.bodyTurn p q v⟩
  exact ⟨h,m.endHead,m.live.turn,m.endTurn,
    by rw [m.live.turn_top,m.active.turn_top,m.height]⟩

end Sync
end BM.Table.Free.Return
