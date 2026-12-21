import ParenFlight
/-!
Splice a projected prefix back into a marked table. A surviving
edge into the projection can only reach the anchor or the
earlier background.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

structure Exchange (P Q U : Table h) (a s p : Nat) : Prop extends Slot P Q a s p U.n where
  mp : P.Marked
  mu : U.Marked
  pre : Pre U Q
  strict : ∃ r, Diff P U U.n r

namespace Exchange
theorem mq (w : Exchange P Q U a s p) : Q.Marked :=
  w.flip.marked w.mp (by rw [w.pre.take_eq];exact w.mu)
theorem lex (w : Exchange P Q U a s p) : P ≺ₗ Q := by
  obtain ⟨_,e⟩ := w.strict
  exact (e.rightExt w.pre).lex

theorem active [R : Rank h] (w : Exchange P Q U a s p) (st : (P.take p).Standard) :
    P ≼ʳ Q := by
  obtain ⟨r,e⟩ := w.strict
  have v := w.toSlot
  rcases Nat.eq_or_lt_of_le w.right with eq|lt
  · rw [←eq] at v
    have d := e.rightExt w.pre
    rw [←eq] at d
    exact v.hinge.replace w.mp w.mq st d
  have same : P.take a=Q.take a := by
    apply take_same _ (Nat.le_trans w.left w.le) (Nat.le_trans w.right w.ge)
    intro i hi r
    rw [e.cols _ (Nat.lt_of_le_of_lt hi lt),w.pre.eq (Nat.le_trans hi w.right)]
  apply (v.reanchor (Nat.le_refl _) w.left w.right same).desc w.mp w.mq
  rw [w.pre.take_eq]
  apply w.mu.reaches st
  intro l
  exact (P.desc_take p).noLess (e.lex.trans l)

theorem fromImage [R : Rank h] {f : Nat → Nat} (w : Exchange P Q U a s x)
    (im : Image U (P.take x) a s f) : Q ≼ʳ P :=
  w.flip.hinge.image w.mq w.mp (f := f) (by rw [w.pre.take_eq];exact im)

end Exchange

namespace Flight

theorem exchange (w : Flight P x Y Z C G d) (_px : p ≤ x)
    (cut : Wall P G.root p) (cap : Capped P G.root G.top p) :
    Exchange P (P.stitch (Z.quotient G d) p) (Z.quotient G d) G.root G.top p := by
  have v := w.view
  refine ⟨(cut.detached w.mp cap).slot v.extent.1 ?_,w.mp,v.fresh,P.stitch_pre _ _,w.improve⟩
  intro i r hi
  rw [v.fix hi,w.past (Nat.lt_of_le_of_lt hi.le w.anchor)]

variable [R : Rank h]

theorem active (w : Flight P x Y Z C G d) (z : Segment P G.root x p l)
    (act : Z ≠ P.take x ∨ x<l) (cap : Capped P G.root G.top p) :
    Advance P (P.stitch (Z.quotient G d) p) := by
  have e := w.exchange (Nat.le_of_lt z.gt) z.left cap
  refine ⟨e.mq,e.lex,e.active (w.before z.gt),?_⟩
  apply (w.store z act).image e.flip.hinge w.mp e.mq (f := move G.root (d*G.w))
  rw [e.pre.take_eq];exact w.view.image

theorem closed (w : Flight P x Y Z C G d) (hs : 1 < G.top)
    (cut : Wall P G.root x) (eq : Z=P.take x) (cap : Capped P G.root G.top x) :
    Advance P (P.stitch (Z.quotient G d) x) := by
  have e := w.exchange (Nat.le_refl _) cut cap
  exact ⟨e.mq,e.lex,w.pilot.closed e.toSlot hs w.mp e.mq eq.symm e.pre,
    e.fromImage (f := move G.root (d*G.w)) (by rw [←eq];exact w.view.image)⟩

end Flight
end BM.Table
