import ParenPullPath
/-!
Raising a column on a return. Find the earliest column with
a path to the anchor and the same high suffix.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def ledge (P : Table h) (n t m i : Nat) :=
  n ≤ i ∧ Chain P (m-1) i t ∧ P.inheritAt i m t = P.take i

instance : Decidable (P.ledge n t m i) := by unfold ledge;infer_instance

def launch (P : Table h) (n t m : Nat) :=
  first (fun i => decide (P.ledge n t m i)) P.n

structure Rise (P : Table h) (n t m x : Nat) : Prop extends Fair P n t m where
  high : 1<m
  height : m≤h
  lo : n≤x
  up : x≤P.n
  path : Chain P (m-1) x t
  tie : P.Tie (m-1) t x

structure Launch (P : Table h) (n t m x : Nat) : Prop extends Rise P n t m x where
  early : ∀ ⦃i⦄, n ≤ i → i<x → Chain P (m-1) i t → P.Tie (m-1) t i → False

theorem Band.protect (w : Band P n t m) (hi : n ≤ i) (hu : i ≤ P.n)
    (hr : 0<r) (c : Chain P r i j) (gt : t<j) : n ≤ j := by
  induction c with
  | refl => exact hi
  | step c ih =>
    refine ih ?_ (Nat.le_trans (P.le _ _) hu) gt
    have := Nat.lt_of_lt_of_le gt c.le
    exact Nat.le_of_not_gt fun h => Nat.not_le_of_lt this (w.outer hi hu hr h).le

namespace Rise
theorem lt (w : Rise P n t m x) : t<x := Nat.lt_of_lt_of_le w.before w.lo

theorem crown (w : Rise P n t m x) : Crown P x m t :=
  ⟨w.mp,w.pos,w.lt,w.up,by have := w.high;omega,w.height,w.path⟩

theorem hit (w : Rise P n t m x) : P.ledge n t m x :=
  ⟨w.lo,w.path,w.crown.eq.mpr w.tie⟩

theorem launch_point (w : Rise P n t m x) : Launch P n t m (P.launch n t m) := by
  let f := fun i => decide (P.ledge n t m i)
  have d := (BM.first.spec f P.n).2.2
  have a := d x (by have := w.lt;omega) w.up (decide_eq_true w.hit)
  have e : P.ledge n t m (P.launch n t m) := of_decide_eq_true (BM.first.hit a.1)
  have l : P.launch n t m ≤ P.n := BM.first.le _ _
  have cr : Crown P (P.launch n t m) m t :=
    ⟨w.mp,w.pos,Nat.lt_of_lt_of_le w.before e.1,l,w.crown.row,w.height,e.2.1⟩
  refine ⟨⟨w.toFair,w.high,w.height,e.1,l,e.2.1,cr.eq.mp e.2.2⟩,?_⟩
  intro i hi h c tie
  have it := Nat.lt_of_lt_of_le w.before hi
  have il : i ≤ P.n := by omega
  have b : Crown P i m t := ⟨w.mp,w.pos,it,il,w.crown.row,w.height,c⟩
  exact Nat.not_le_of_lt h (d i (by omega) il
    (decide_eq_true (show P.ledge n t m i from ⟨hi,c,b.eq.mpr tie⟩))).2

theorem cell (w : Rise P n t m x) : P.p x m=P.p t m :=
  w.tie _ (by have := w.high;omega)

theorem down (w : Rise P n t m x) (c : Chain P (m-1) x i) (hi : t<i) :
    n≤i ∧ Chain P (m-1) i t :=
  ⟨w.protect w.lo w.up (by have := w.high;omega) c hi,w.path.squeeze c (Nat.le_of_lt hi)⟩

theorem left_parent (w : Rise P n t m x) (c : Chain P (m-1) i t) (hi : i≤P.n)
    (ht : P.p i m < t) : P.p i m ≤ P.p t m := by
  have p : Chain P (m-1+1) i (P.p i m) := by
    rw [Nat.sub_add_cancel w.crown.row];exact .one _ _ _
  have z := w.ord.interval hi p c (Nat.le_of_lt ht)
  rw [Nat.sub_add_cancel w.crown.row] at z
  exact (z.next (Nat.ne_of_gt ht)).le

theorem right_parent (w : Rise P n t m x) (c : Chain P (m-1) x i) (hi : t<i) :
    P.p t m ≤ P.p i m := by
  have p : Chain P (m-1+1) x (P.p t m) := by
    rw [Nat.sub_add_cancel w.crown.row,←w.cell];exact .one _ _ _
  have l := Nat.lt_trans (P.lt w.pos m) hi
  have z := w.ord.interval w.up p c (Nat.le_of_lt l)
  rw [Nat.sub_add_cancel w.crown.row] at z
  exact (z.next (Nat.ne_of_gt l)).le

theorem top_order (w : Rise P n t m x) (hi : n≤i) (hu : i≤P.n)
    (p : Chain P (m-1) i t) (eq : P.p i m=P.p t m) : P.InOrder (m-1) t i := by
  have := w.high
  refine w.order hi (by unfold Inspect;omega) ⟨by have := w.height;omega,w.pos,
    Nat.lt_of_lt_of_le w.before hi,hu,p,?_⟩
  rw [Nat.sub_add_cancel w.crown.row,eq]

end Rise
end BM.Table
