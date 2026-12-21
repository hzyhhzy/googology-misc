import ParenReflect
/-!
Exact projection of the last column, with no cap. This only
requires an ordinary reference above the common past, and an
uncut image of the last column of the marked table.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h}

theorem Marked.raise_high (w : Z.Marked) (ha : 0 < a)
    (mid : Z.p Z.n s = Z.p a s) (hr : s ≤ r) :
    (Z.raiseAt a s).p a r = Z.p Z.n r := by
  rcases Nat.eq_or_lt_of_le hr with e|e
  · subst r
    rw [Z.raise_low _ (Nat.le_refl _),mid]
  by_cases hh : h < r
  · rw [above _ hh,above _ hh]
  unfold raiseAt
  rw [build_p (Nat.le_refl _) (by omega) (by omega)]
  · simp [e]
  simp only [e,and_self,↓reduceIte]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (w.row_le (Nat.le_refl _) hr) (Nat.le_of_eq mid)) (Z.lt ha _)

theorem Marked.raise_slide (w : Z.Marked) (ha : 0 < a)
    (e : Z.n = a+d) (mid : Z.p Z.n s = Z.p a s)
    (low : ∀ r, r < s → Chain Z r Z.n a) :
    Slide (Z.raiseAt a s) Z a d s := by
  refine ⟨ha,Nat.le_refl _,e,?_,?_,?_,?_⟩
  · intro i r h
    exact (Z.raise_fixed (by omega) (by omega)).symm
  · intro r hr
    rw [←e,w.raise_high ha mid hr]
  · intro r hr;rw [←e];exact low _ hr
  intro i hi hu
  rw [raise_n] at hu;omega

theorem Common.project_slide (f : Common Z C) (w : Deck C a (a+d) s)
    (clear : Z.cutAt a (a+d) = 0) :
    Slide (Z.project a (a+d)) Z a d s := by
  have len := f.len
  have endV := w.endV
  have le := w.pos
  let U := Z.project a (a+d)
  have n : U.n=Z.n-d := by rw [show U=Z.project a (a+d) from rfl,project_n,Nat.add_sub_cancel_left]
  have last : ∀ r, Z.p Z.n r = move a d (U.p U.n r) := by
    intro r
    by_cases hz : r=0
    · subst r;rw [base,base,n,move_ge (by omega : a ≤ Z.n-d-1)];omega
    have hr : 0 < r := by omega
    have e := Z.project_clear w.pos (by omega : a ≤ a+d) (by omega) clear hr
    change Z.p Z.n r = move a d ((Z.project a (a+d)).p (Z.project a (a+d)).n r)
    rw [e]
    have q := move_sink (by omega : a ≤ a+d) ((cutAt_spec le).mp clear _ hr)
    rw [Nat.add_sub_cancel_left] at q;exact q.symm
  change Slide U Z a d s
  refine ⟨le,by omega,by omega,?_,?_,?_,?_⟩
  · intro i r hi
    exact (Z.project_past (by omega : i < U.n) _).symm
  · intro r hr
    rw [f.past (by omega : a+d < Z.n),w.high hr,←f.past (by omega : a < Z.n)]
    exact (Z.project_past (by omega : a < U.n) _).symm
  · intro r hr
    exact (w.back hr).same (fun _ _ hi => f.past (by omega) _)
  intro i hi hu r
  rcases Nat.eq_or_lt_of_le hu with eq|lt
  · subst i;rw [show U.n+d=Z.n by omega];exact last r
  rw [f.past (by omega : i+d < Z.n),w.copy (by omega : a+d < i+d) (by omega),Nat.add_sub_cancel_left,
    Nat.add_sub_cancel,←f.past (by omega : i < Z.n)]
  exact congrArg (move a d) (Z.project_past lt _).symm

structure Exterior (Z C G : Table h) (d r : Nat) : Prop extends Orbit C G d where
  mark : Z.Marked
  down : Fall Z C
  out : OutAt Z C G.root r
  prevRow : C.n=G.root+d*G.w → G.top < r

namespace Exterior
theorem n (w : Exterior Z C G d r) : Z.n=C.n := w.down.common.len

theorem small (w : Exterior Z C G d r) (hr : r ≤ i) : Z.p Z.n i < G.root :=
  Nat.lt_of_le_of_lt (w.mark.row_le (Nat.le_refl _) hr) w.out.left

theorem clear (w : Exterior Z C G d r) (e : G.root+d*G.w < C.n) :
    C.cutAt G.root (G.root+d*G.w)=0 :=
  (w.base.deck e).no_cap (w.steady e) w.out.ref w.out.right

theorem uncut (w : Exterior Z C G d r) (e : G.root+d*G.w < C.n) :
    Z.cutAt G.root (G.root+d*G.w)=0 := by
  apply (cutAt_spec w.live.pos).mpr
  intro i hi
  by_cases low : i < r
  · rw [w.out.low _ low];exact (cutAt_spec w.live.pos).mp (w.clear e) i hi
  exact fun m => Nat.not_le_of_lt (w.small (by omega)) m.1

theorem slide (w : Exterior Z C G d r) :
    Slide (Z.quotient G d) Z G.root (d*G.w) G.top := by
  rcases Nat.eq_or_lt_of_le w.left with eq|lt
  · have endZ := w.n.trans eq.symm
    have hi := w.prevRow eq.symm
    have h := w.lt
    rw [quotient,if_pos endZ]
    apply w.mark.raise_slide w.live.pos endZ
    · rw [w.out.low _ hi,(w.base.head_ready eq.symm).mid,←w.down.old (by omega : G.root < Z.n)]
    intro i low
    have c := (w.base.head_slide eq.symm).low low
    rw [eq] at c
    rw [←w.n] at c
    apply c.same
    intro j _ hj
    rcases Nat.eq_or_lt_of_le hj with h|l
    · rw [h,w.out.low _ (by omega : i < r),w.n]
    exact (w.down.old l _).symm
  rw [quotient,if_neg (by rw [w.n];omega : ¬Z.n = G.root+d*G.w)]
  exact w.down.common.project_slide (w.base.deck lt) (w.uncut lt)
end Exterior

end BM.Table
