import ParenAim
/-!
Row-one crossing. The last cut before x with no later edge
entering the discarded part determines the first root still in use.
All positions and cuts are computed by bounded searches.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat}

structure Focus (P : Table h) (x : Nat) : Prop where
  mp : P.Marked
  pos : 0 < x
  le : x ≤ P.n
  st : (P.take (x-1)).Standard
  bad : ¬ (P.take x).Standard

namespace Focus

theorem len (w : Focus P x) : (P.take x).n = x := Nat.min_eq_left w.le

theorem before (w : Focus P x) (e : i < x) : (P.take i).Standard :=
  w.st.desc (take_pre_of_le P (by omega : i ≤ x-1)).desc

theorem prior (w : Focus P x) (e : i < x) : (P.take i).Ordinary :=
  (w.before e).ordinary

theorem drop (w : Focus P x) : (P.take x).drop.Standard := by
  rw [Table.drop,w.len,take_take,Nat.min_eq_right (Nat.sub_le _ _)]
  exact w.st

theorem find [R : Rank h] (mp : P.Marked) (bad : ¬P.Standard) : Focus P P.failure := by
  obtain ⟨hp,hx,bad,good⟩ := failure_spec bad
  rw [Table.drop,take_n,Nat.min_eq_left hx,take_take,Nat.min_eq_right (Nat.sub_le _ _)] at good
  exact ⟨mp,hp,hx,good,bad⟩

theorem forest (w : Focus P x) (hi : i < x) (c : Chain P 1 i y)
    (lo : y ≤ z) (up : z ≤ i) : Chain P 1 z y := by
  have ln : i ≤ (P.take i).n := by rw [take_n];have := w.le;omega
  exact ((w.prior hi).forest ln (c.cut (P.take_pre _) ln) lo up).pre (P.take_pre _)
    (Nat.le_trans up ln)

end Focus

def gapStart (P : Table h) (x : Nat) :=
  first (fun i => decide (P.p x 1 < i ∧ P.p i 1 < P.p x 1)) (x-1)

structure Crack (P : Table h) (x j b : Nat) : Prop extends Focus P x where
  left : P.p x 1 ≤ j
  skip : P.p (j+1) 1 < P.p x 1
  edge : j+1 < x
  first : ∀ i, P.p x 1 < i → i ≤ j → P.p x 1 ≤ P.p i 1
  cut : b = P.prevWall j x + 1

namespace Crack

theorem find (w : Focus P x) (hit : P.gapStart x ≠ 0) :
    Crack P x (P.gapStart x-1) (P.prevWall (P.gapStart x-1) x + 1) := by
  have d : P.p x 1 < P.gapStart x ∧ P.p (P.gapStart x) 1 < P.p x 1 :=
    of_decide_eq_true (BM.first.hit hit)
  have h : P.gapStart x ≤ x-1 := BM.first.le _ _
  have e : P.gapStart x-1+1=P.gapStart x := by omega
  refine ⟨w,by omega,by rw [e];exact d.2,by omega,?_,rfl⟩
  intro i hi hi'
  exact Nat.le_of_not_gt fun z => BM.first.earlier (by omega : 0 < i)
    (by omega : i < P.gapStart x) (decide_eq_true ⟨hi,z⟩)

theorem vx (w : Crack P x j b) : 0 < P.p x 1 := by have := w.skip;omega

theorem hh (w : Crack P x j b) : 1 ≤ h :=
  (P.bound (by omega : 0 < 1) (Nat.ne_of_gt w.vx)).2.1

theorem firstCut (w : Crack P x j b) : j < b ∧ b ≤ x ∧ Wall P j (b-1) := by
  obtain ⟨h1,h2⟩ := P.prevWall_spec (by have := w.edge;omega : j < x) w.le
  have := h2.base
  rw [w.cut,Nat.add_sub_cancel]
  exact ⟨by omega,by omega,h2⟩

theorem noWall (w : Crack P x j b) (hb : b ≤ i) (hi : i < x) :
    ¬Wall P j i := by
  intro d
  have := prevWall_ge d hi
  have := w.cut
  omega

theorem root (w : Crack P x j b) (e : b < x) :
    P.p b 1 < P.p x 1 ∧ Chain P 1 (P.p x 1) (P.p b 1) := by
  obtain ⟨jb,_,v⟩ := w.firstCut
  have h1 := v.edge (by omega : b-1 < b) (Nat.le_of_lt (Nat.lt_of_lt_of_le e w.le))
    (Nat.le_sub_one_of_lt (P.lt (by omega : 0 < b) _))
  have h2 := w.forest e (.one _ 1 b) (by omega : P.p b 1 ≤ j+1) (by omega)
  have l := (h2.next (by omega)).le
  have low := w.skip
  have le := w.left
  exact ⟨by omega,w.forest e (.one _ 1 b) (by omega) (by omega)⟩

end Crack

end BM.Table
