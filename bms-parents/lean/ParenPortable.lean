import ParenLocalCut
/-!
Compare two tails in every common embedding of their prefix.
This includes finite descents, contractions in both directions
and the composition of such operations.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

variable [R : Rank h]

structure Portable (X Y : Table h) (a : Nat) : Prop where
  mx : X.Marked
  my : Y.Marked
  ax : a≤X.n
  ay : a≤Y.n
  old : X.take a=Y.take a
  rank : ∀ ⦃U V : Table h⦄ ⦃k : Nat⦄ ⦃f : Nat → Nat⦄, Chart X U a k f → Chart Y V a k f →
    U.take (a+k)=V.take (a+k) → U.Marked → V.Marked → U ≼ʳ V

namespace Portable
theorem compare (w : Portable X Y a) (x : Rebase X U a b f) (y : Rebase Y V a b g)
    (bg : U.take b=V.take b) (same : ∀ i, i≤a → f i=g i)
    (mu : U.Marked) (mv : V.Marked) : U ≼ʳ V := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le x.le
  have eq : retarget a (a+k) g=retarget a (a+k) f := by
    funext i;unfold retarget;split
    · exact (same _ (by assumption)).symm
    rfl
  have q := y.chart
  rw [eq] at q
  exact w.rank x.chart q bg mu mv

theorem trans (w : Portable X Y a) (z : Portable Y Z a) : Portable X Z a := by
  refine ⟨w.mx,z.my,w.ax,z.ay,w.old.trans z.old,?_⟩
  intro U V k f x y bg mu mv
  obtain ⟨B,b,s⟩ := x.freshWith w.old w.ay
  have mb := b.marked w.my (by rw [←s];exact mu.take _)
  exact (w.rank x b s mu mb).trans (z.rank b y (s.symm.trans bg) mb mv)

theorem desc (my : Y.Marked) (ax : a≤X.n) (ay : a≤Y.n) (old : X.take a=Y.take a)
    (v : Desc Y X) : Portable X Y a := by
  refine ⟨my.desc v,my,ax,ay,old,?_⟩
  intro U V k f x y bg _ mv
  exact x.transport y.toRebase old bg (fun _ _ => rfl) my mv v

theorem join (w : Portable X Y a) (e : Emb (X.take a) A f) (ma : A.Marked) :
    A.join X a f ≼ʳ A.join Y a f := by
  have p := e.join w.ax
  rw [w.old] at e
  have q := e.join w.ay
  exact w.compare p q ((A.join_take X a f).trans (A.join_take Y a f).symm) (fun _ _ => rfl)
    (p.marked w.mx (by rw [join_take];exact ma)) (q.marked w.my (by rw [join_take];exact ma))

theorem weak (w : Portable X Y a) : X ≼ʳ Y :=
  w.compare (.id _ w.ax) (.id _ w.ay) w.old (fun _ _ => rfl) w.mx w.my

end Portable

theorem Tucked.outward (w : Tucked X Y a) : Portable X Y a :=
  ⟨w.mx,w.my,Nat.le_trans (Nat.le_of_lt w.after) w.short,Nat.le_of_lt w.after,w.old,w.upper⟩

theorem Tucked.inward (w : Tucked X Y a) : Portable Y X a :=
  ⟨w.my,w.mx,Nat.le_of_lt w.after,Nat.le_trans (Nat.le_of_lt w.after) w.short,w.old.symm,
    fun _ _ _ _ y x bg my mx => (w.compare x.toRebase y.toRebase bg.symm
      (fun _ _ => rfl) mx my).2⟩

theorem Piece.restore (w : Piece P m t u i j d y z s) :
    Portable (P.mounted m u i d j) (P.segmentCap u i j d z s) (d+P.offset u i d-1) :=
  w.short.outward.trans (.desc w.localBand.mp (Nat.le_of_lt w.short.after)
    (Nat.le_trans (Nat.sub_le _ _) w.localBand.start) w.localPre.symm w.localDesc)

theorem Ballot.portable (w : Ballot P X m t u) (q : Candidate P Y m t u)
    (big : ¬X ≺ₗ Y) : Portable (Y.repin P.n t u) (X.repin P.n t u) (P.n-1) :=
  .desc w.trunk.mx (Nat.le_trans (Nat.sub_le _ _) q.trunk.start)
    (Nat.le_trans (Nat.sub_le _ _) w.trunk.start)
    (q.actual.trans w.actual.symm) (w.reaches q big)

theorem Piece.acceptBallot (w : Piece P m t u i j d y z s) (q : Ballot P X m t u)
    (big : ¬X ≺ₗ P.reduced m t d z s) :
    Portable ((P.raw m t d z s).repin P.n t u) (X.repin P.n t u) (P.n-1) :=
  w.tucked.outward.trans (q.portable w.selected big)

end BM.Table
