import ParenStored
/-!
Change an anchor to a larger parent at the selected row and
clear all higher rows. Its earlier parent remains on the new path.
This applies to the first row as well.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat}

theorem Marked.aim (mp : P.Marked) (hu : u < P.n) (hs : 0 < s) (hh : s ≤ h)
    (c : Chain P (s-1) P.n u) : (P.weaken s u).Marked := by
  have hn := Nat.lt_of_le_of_lt (Nat.zero_le _) hu
  apply Marked.from_drop (P := P.weaken s u) (by rw [(P.weaken_common _ _).drop];exact mp.take _) hn
  intro r hr he
  rw [weaken_n] at he ⊢
  have le : r+1 ≤ s := by
    by_cases e : s < r+1
    · exact False.elim (he (P.weaken_high u e))
    omega
  rw [P.weaken_low u le]
  apply (P.weaken_common s u).flip.path (P.lt hn _)
  rcases Nat.eq_or_lt_of_le le with e|e
  · rw [e,weaken_at hu hs hh]
    rw [show s-1=r by omega] at c
    exact c.next (Nat.ne_of_gt hu)
  rw [P.weaken_low u e]
  exact mp _ (Nat.le_refl _) _

def aim (P : Table h) (b s u p : Nat) := P.stitch ((P.take b).weaken s u) p

structure Aimed (P Q : Table h) (b s u p : Nat) : Prop extends Hinge P Q b s p b where
  mp : P.Marked
  mq : Q.Marked
  up : Diff P Q b s
  toU : Q.p b s = u
  clear : ∀ r, s < r → Q.p b r = 0

theorem Detached.aimed (w : Detached P b s p)
    (mp : P.Marked) (lt : P.p b s < u) (ub : u < b) (hs : 0 < s) (hh : s ≤ h)
    (touch : Chain P (s-1) b u) (back : Chain P s u (P.p b s)) :
    Aimed P (P.aim b s u p) b s u p := by
  have bn : b ≤ P.n := Nat.le_trans w.base w.le
  have eq : (P.take b).n = b := Nat.min_eq_left bn
  have c := touch.cut (P.take_pre b) (by omega)
  have m := (mp.take b).aim (by omega : u < (P.take b).n) hs hh (by rw [eq];exact c)
  let X := (P.take b).weaken s u
  let Q := P.aim b s u p
  have n : X.n = b := eq
  have pre : Pre X Q := P.stitch_pre X p
  have e : Hinge P Q b s p b := by
    suffices Hinge P Q b s p X.n by rwa [n] at this
    apply w.hinge (Q := X) (by omega)
    intro i r hi
    have := hi.le
    unfold X
    rw [weaken_fixed _ _ (by omega) (by unfold Safe at hi;omega),P.take_p (by omega : i ≤ b)]
  have hit : Q.p b s = u := by
    rw [←pre.eq (by omega : b ≤ X.n)]
    have a := weaken_at (by omega : u < (P.take b).n) hs hh
    rw [eq] at a; exact a
  have fall : Chain Q s (Q.p b s) (P.p b s) := by
    rw [hit]
    exact back.same fun _ _ h => e.flip.past (Nat.lt_of_le_of_lt h ub) _
  refine ⟨e,mp,e.flip.prolong fall mp pre n m,
    ⟨by omega,bn,e.ge,fun _ h => e.past h,
      fun _ h => e.same (Nat.le_refl _) h,by rw [hit];exact lt⟩,hit,?_⟩
  intro r hr
  rw [←pre.eq (by omega : b ≤ X.n)]
  have z := (P.take b).weaken_high u hr
  rw [eq] at z;exact z

theorem Aimed.lower [R : Rank h] (w : Aimed P Q b s u p)
    (st : (P.take p).Standard) : P ≼ʳ Q :=
  w.toHinge.replace w.mp w.mq st w.up

theorem Aimed.upper [R : Rank h] (w : Aimed P Q b s u p)
    (z : Stored P p X) (low : ∀ r, r < s → Chain X r X.n b)
    (hit : Chain X s X.n u) : Q ≼ʳ P := by
  apply z.point w.flip w.mp w.mq w.up.pos low
  intro r _ hr
  rcases Nat.eq_or_lt_of_le hr with e|l
  · rw [←e,w.toU];exact hit
  rw [w.clear _ l];exact .zero _ _ _

end BM.Table
