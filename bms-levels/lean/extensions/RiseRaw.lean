import RiseRows
/-! Exact input blocks with an arbitrary continuation. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


structure Raw (P : Table h) (a m : Nat) (S : Spine) (T : Tail) : Prop
    extends Seed P a m S T where
  end_le : a+S.span ≤ P.n
  cells : ∀ ⦃i r⦄, 0 < i → i ≤ S.span → 0 < r → P.p (a+i) r = S.raw a T i r

namespace Raw

theorem fixed (w : Raw P a m S T) (le : a+S.span ≤ Q.n)
    (eq : ∀ ⦃i⦄, i ≤ a+S.span → ∀ r, Q.p i r = P.p i r) :
    Raw Q a m S T := by
  refine ⟨w.toSeed.fixed (by omega) (fun _ hi => eq (by omega)),le,?_⟩
  intro i r hi hi' hr
  rw [eq (by omega : a+i ≤ a+S.span),w.cells hi hi' hr]

theorem ext (w : Raw P a m S T) (e : Pre P Q) : Raw Q a m S T :=
  w.fixed (Nat.le_trans w.end_le e.le)
    (fun _ hi r => (e.eq (Nat.le_trans hi w.end_le) r).symm)

theorem cut (w : Raw P a m S T) : Raw (P.take (a+S.span)) a m S T :=
  w.fixed (by rw [take_n];have := w.end_le;omega) (fun _ hi => P.take_p hi)

theorem head (w : Raw P a m S T) (hi : 0 < i) (hi' : i < S.span) :
    Head P (a+i) (a+i-1) (S.atDepth i) := by
  intro r hr
  rw [w.cells hi (Nat.le_of_lt hi') hr,S.raw_head _ _ hi hi']

theorem first (w : Raw P a m S T) : Head P (a+1) a S.depth := by
  have := w.head Nat.one_pos S.span_le
  rw [Spine.at_one,Nat.add_sub_cancel] at this
  exact this

theorem last (w : Raw P a m S T) (hr : 0 < r) : P.p (a+S.span) r = (S.leaf a T).get r := by
  rw [w.cells (by have := S.span_le;omega) (Nat.le_refl _) hr,Spine.raw_last]

theorem back (w : Raw P a m S T) (hr : S.mass < r) :
    P.p (a+S.span) r = T.get (r-S.mass) := by
  rw [w.last (by omega : 0 < r),S.leaf_back _ _ hr]

theorem inner (w : Raw P a m S T) (hr : 0 < r) (hs : r ≤ S.mass) :
    a < P.p (a+S.span) r := by
  rw [w.last hr];exact (S.leaf_range a T hr hs).1

theorem advance (w : Raw P a m (.more d b S) T) :
    Raw P (a+1) m S (T.push (a+1) b) := by
  have l := w.end_le
  rw [Spine.span] at l
  refine ⟨w.shift w.first,by omega,?_⟩
  intro i r hi hi' hr
  rw [show a+1+i = a+(i+1) by omega,w.cells (Nat.succ_pos _) (by rw [Spine.span];omega) hr,
    Spine.raw,if_neg (by omega : ¬i+1 = 1)]
  rfl

theorem tracking (w : Raw P a m S T) :
    Tail.Track P (a+S.span-1) m (S.leaf a T) := by
  induction S generalizing a T with
  | tip d b =>
    rw [Spine.span,Spine.leaf,show a+2-1=a+1 by omega]
    have f := w.first
    exact (w.track.lift (fun _ hr => f.path w.pos w.legal.depth_pos
      (Nat.le_trans hr w.height))).push (by omega) _
  | more d b S ih =>
    rw [Spine.span,Spine.leaf,show a+(S.span+1)-1=a+1+S.span-1 by omega]
    exact ih w.advance

theorem ctrl (w : Raw P a m S T) : P.control (a+S.span) = S.mass + T.len := by
  rw [← S.leaf_len a T]
  apply control_unique
  · right
    have u : 0 < (S.leaf a T).len := by rw [Spine.leaf_len];have := w.legal.mass_pos;omega
    rw [w.last u]
    exact Nat.ne_of_gt (w.tracking.pos u (Nat.le_refl _))
  intro r hr
  rw [w.last (by omega : 0 < r)]
  exact (S.leaf a T).zero (.inr hr)

theorem zero (w : Raw P a m S T) (hr : m < r) : P.p (a+S.span) r = 0 :=
  P.above_control (by rw [w.ctrl];have := w.small;omega)

theorem low (w : Raw P a m S T) (hi : a < i) (hi' : i ≤ a+S.span) :
    P.p i 1 = i-1 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
  rcases Nat.eq_or_lt_of_le (show u ≤ S.span by omega) with e|e
  · subst u;rw [w.last Nat.one_pos,Spine.leaf_first w.legal]
  have hd := (Spine.level w.legal (show 0 < u by omega)).1
  exact (w.head (by omega) e).low Nat.one_pos (by have := w.legal.depth_pos;omega)

theorem path (w : Raw P a m S T) (hi : a ≤ i) (hi' : i ≤ j) (hj : j ≤ a+S.span) :
    Chain P 1 j i := by
  induction j with
  | zero => rw [show i=0 by omega];exact .refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact .refl _
    apply Chain.step
    rw [w.low (by omega) hj]
    exact ih (by omega) (by omega)

end Raw
end BM.Table.Rise
