import ParenRowOne
/-!
The copies removed in a first-row projection end just before
the last head. The actual marked input has precisely the same
first-row paths as its ordinary witness.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

def rowFront (P : Table h) (x : Nat) (G : Table h) (d : Nat) :=
  (P.take x).lop (G.root-1) (G.root-1+d*G.w)

namespace GateSource
theorem inside (w : GateSource P x Y C G d) (hi : i < x) (z : Chain P 1 x i)
    (lt : i < y) (hy : y ≤ x) : i ≤ P.p y 1 := by
  have p := z.next (Nat.ne_of_gt hi)
  rcases Nat.eq_or_lt_of_le hy with e|l
  · rw [e];exact p.le
  have c := w.nearest
  rw [Nearby,base] at c
  have f := w.forest (by omega : x-1 < x) (c.trans p)
    (Nat.le_of_lt lt) (by omega : y ≤ x-1)
  exact (f.next (Nat.ne_of_gt lt)).le

theorem copied (w : GateSource P x Y C G d) (hs : G.top=1) :
    P.p (G.root+d*G.w) 1=P.p G.root 1 := by
  rw [←w.first w.endV,←w.first (Nat.le_of_lt w.anchor),w.stage.sibling_root hs]

theorem localWall (w : GateSource P x Y C G d) (hs : G.top=1) :
    Wall (P.take x) (G.root-1) (G.root-1+d*G.w) := by
  have := w.stage.live.pos
  have := w.endV
  have := w.len
  refine ⟨by omega,by omega,?_⟩
  intro i hi hu hq
  rw [P.take_p (by omega : i ≤ x)] at hq ⊢
  by_cases eq : i=G.root+d*G.w
  · rw [eq,w.copied hs];have := P.lt w.stage.live.pos 1;omega
  have := w.inside (by omega) w.toCopy (by omega : G.root+d*G.w < i) (by omega)
  omega

theorem rowSeries (w : GateSource P x Y C G d) (hs : G.top=1) :
    Series (P.take x) G.drop (P.rowFront x G d) (G.root-1) G.w d := by
  have g := w.stage.strip hs (Pre.refl _)
  refine ⟨⟨g.width,?_⟩,(w.localWall hs).lop (w.mp.take _)⟩
  intro j hj
  have hw := Nat.mul_le_mul_right G.w hj
  change (j+1)*G.w ≤ _ at hw
  have := w.stage.live.pos
  have := w.endV
  rw [w.via.common.prefixEq (by rw [w.len];omega : G.root-1+(j+1)*G.w < (P.take x).n)]
  exact g.copy hj

theorem rowTwin (w : GateSource P x Y C G d) (hs : G.top=1) :
    TwinView (P.take x) Y (P.rowFront x G d) (Y.quotient G d)
      (G.root-1+1) (d*G.w) 1 :=
  (w.rowSeries hs).cut.row_view (w.stage.detach_sibling hs) w.via
    (by have := w.stage.live.pos;have := w.stage.extent.1;omega)

theorem rowSibling [R : Rank h] (w : GateSource P x Y C G d) (hs : G.top=1) :
    Sibling G.drop (P.rowFront x G d) (G.root-1) := by
  apply (w.rowTwin hs).absorber w.stage.sibling (w.stage.std.take _) (w.mp.take _)
  rw [w.ny,w.one,w.len,P.take_p (Nat.le_refl _)]

theorem rowShort (w : GateSource P x Y C G d) (hs : G.top=1) :
    (P.rowFront x G d).n ≤ G.drop.n+1 := by
  rw [(w.rowTwin hs).agree.len,drop_n];have := w.stage.extent.2.1;omega

theorem rowDiff (w : GateSource P x Y C G d) (hs : G.top=1) :
    ∃ r, Diff (P.take x) (P.rowFront x G d) (P.rowFront x G d).n r := by
  obtain ⟨_,e⟩ := w.stage.raised
  exact (w.rowTwin hs).improve (Nat.mul_pos w.stage.pos w.stage.live.wpos) e

end GateSource
end BM.Table
