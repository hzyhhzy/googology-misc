import ParenSpine
/-!
At an inactive final interval, insert a lowered copy. If its
inherited suffix is strictly larger at the earlier anchor,
this yields a strict lexicographic advance of equal rank.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p : Nat}

structure Inherited (P Q : Table h) (b r t p : Nat) : Prop extends Hinge P Q b r p b where
  pre : Pre (P.inheritAt b r t) Q
  mp : P.Marked
  mq : Q.Marked

theorem Crown.attach (w : Crown P b r t) (o : (P.take b).Ordinary) (low : P.p b r < t)
    (d : Detached P b r p) : Inherited P (P.stitch (P.inheritAt b r t) p) b r t p := by
  let X := P.inheritAt b r t
  let Q := P.stitch X p
  have pre : Pre X Q := P.stitch_pre X p
  have e : Hinge P Q b r p b := by
    suffices Hinge P Q b r p X.n by rw [show X.n=b from w.size] at this;exact this
    apply d.hinge (Q := X) (Nat.le_of_eq w.size.symm)
    intro i s h
    have := h.le
    rcases Nat.eq_or_lt_of_le this with eq|lt
    · rw [eq]
      exact w.under (by unfold Safe at h;have := w.lt;have := w.row;omega)
    exact w.old lt _
  have eq : Q.p b r = P.p t r :=
    (pre.eq (Nat.le_of_eq w.size.symm) _).symm.trans (w.high (Nat.le_refl _))
  have z := w.bridge o low
  have path : Chain Q r (Q.p b r) (P.p b r) := by
    rw [eq]
    exact z.same (fun _ _ hi => e.flip.past
      (Nat.lt_of_le_of_lt hi (Nat.lt_trans (P.lt w.pos _) w.lt)) _)
  exact ⟨e,pre,w.mp,e.flip.prolong path w.mp pre w.size w.tipMark⟩

theorem Inherited.up (e : Inherited P Q b r t p) (c : Crown P b r t)
    (lt : P.take b ≺ₗ P.inheritAt b r t) : ∃ s, r ≤ s ∧ Diff P Q b s := by
  obtain ⟨i,s,d⟩ : ∃ i s, Diff (P.take b) (P.inheritAt b r t) i s :=
    ⟨_,_,lt.difference (by rw [c.size,c.nt];omega)⟩
  have f := (d.leftExt (P.take_pre _)).rightExt e.pre
  have h := f.lt
  have bi : i = b := by
    have := d.left
    rw [c.nt] at this
    by_cases l : i < b
    · rw [e.past l] at h;omega
    omega
  subst i
  refine ⟨s,?_,f⟩
  by_cases u : s < r
  · rw [e.same (Nat.le_refl _) u] at h;omega
  omega

theorem Skip.transit [R : Rank h] (w : Skip P x b r u)
    (ht : (P.take x).top = r) (c : Chain P r u t) (pos : 0 < t) :
    Fall (P.take x) (P.inheritAt x r t) := by
  have v := w.lastCrown
  have start : Fall (P.take x) (P.inheritAt x r u) := by
    rw [v.isCap ht w.edge]
    exact .lower v.live
  exact start.trans (v.fall c pos)

theorem Skip.through [R : Rank h] (w : Skip P x b r u) (z : Segment P b x p x)
    (ht : (P.take x).top = r) (c : Chain P r u t) (pos : 0 < t)
    (w' : Crown P b r t) (e : Inherited P Q b r t p) : Q ≼ʳ P := by
  have f := w.mp.mono (Nat.le_trans (Nat.le_of_lt w.ub) w.crown.le) c (Nat.sub_le r 1)
  have k := w.lastCrown.low f pos
  have d := w.transit ht c pos
  have cut := w.bx
  have ord := w.early 1 (by omega) w.row
  have past : (P.take x).p x r = u := by rw [P.take_p (Nat.le_refl _),w.edge]
  have ne : P.take x ≠ P.inheritAt x r t := by
    intro eq
    rw [eq,k.high (Nat.le_refl _)] at past
    have := c.le
    have := P.lt pos r
    omega
  have saved := w.store_fall ord z.twig d ne (k.under w.row)
  apply saved.point e.flip w.mp e.mq (by have := w.ub;omega)
  · intro s hs;rw [k.size]
    apply (w.under hs).same
    intro i _ hi
    rcases Nat.eq_or_lt_of_le hi with h|h
    · rw [h,k.under hs]
    exact k.old h _
  intro s _ hs
  rw [k.size,←e.pre.eq (Nat.le_of_eq w'.size.symm),w'.high hs,←k.high hs]
  exact .one _ _ _

theorem Skip.inheritMove [R : Rank h] (w : Skip P x b r u) (z : Segment P b x p x)
    (ht : (P.take x).top = r) (c : Chain P r u t) (pos : 0 < t)
    (w' : Crown P b r t) (e : Inherited P Q b r t p)
    (lt : P.take b ≺ₗ P.inheritAt b r t) : Advance P Q := by
  obtain ⟨_,_,d⟩ := e.up w' lt
  exact ⟨e.mq,d.lex,e.toHinge.replace w.mp e.mq (w.before z.gt) d,w.through z ht c pos w' e⟩

end BM.Table
