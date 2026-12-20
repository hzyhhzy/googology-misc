import BMShield
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


namespace Shield

theorem cap (w : Shield P A X C G d x) : A.Capped G.root G.top G.root := by
  intro i r _ _ hr eq
  have z := incoming_hi w.live.pos (by omega) eq
  rw [w.cutA.anchor] at z;omega

theorem slot (w : Shield P A X C G d x) :
    Slot A (A.stitch (X.quotient G d) G.root) G.root G.top G.root (X.quotient G d).n := by
  have region := Region.self (P := A) (a := G.root)
    (by rw [w.cutA.len];have := w.cutA.le;have := w.cutA.lt;omega)
  apply (region.detached w.cutA.ordinary.marked w.cap).slot w.extent.1
  intro i r safe
  rw [w.fix safe,w.cutA.old safe.le]

theorem fresh (_w : Shield P A X C G d x) :
    Pre (X.quotient G d) (A.stitch (X.quotient G d) G.root) := A.stitch_pre _ _

theorem ordinaryQ (w : Shield P A X C G d x) : (A.stitch (X.quotient G d) G.root).Ordinary := by
  apply w.slot.ordinary_of_prefix w.cutA.ordinary (.refl _) w.live w.fresh
    w.proper w.returns
  rw [w.cutA.old (Nat.le_refl _)]
  exact w.aligned

theorem bigger (w : Shield P A X C G d x) : P ≺ₗ A.stitch (X.quotient G d) G.root :=
  w.up w.fresh

theorem rank [R : Rank h] (w : Shield P A X C G d x) :
    P ≈ʳ A.stitch (X.quotient G d) G.root := by
  apply w.cutA.rank.trans
  have ma := w.cutA.ordinary
  have mq := w.ordinaryQ.marked
  refine ⟨w.toStage.restore w.slot w.fresh ma.marked mq ?_,w.pad.low w.slot w.fresh ma mq⟩
  apply take_same _ (by rw [w.cutA.len];have := w.cutA.le;have := w.cutA.lt;omega)
    (Nat.le_of_lt w.live.lt)
  intro i hi r
  rw [w.cutA.old hi,←w.beginX.eq (Nat.le_trans hi (Nat.le_of_lt w.anchor)),
    w.prior (Nat.lt_of_le_of_lt hi w.live.lt)]

end Shield
end BM.Table
