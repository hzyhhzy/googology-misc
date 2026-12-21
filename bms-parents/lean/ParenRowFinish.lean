import ParenRowCut
/-!
Two ways of using sibling absorption. Delete a positive
number of free copies, or retain just the final sibling
and attach surviving first-row edges at its beginning.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}
variable [R : Rank h]

theorem Series.trim_rank (w : Series (P.take x) A U a m d) (b : Sibling A U a)
    (mp : P.Marked) (hx : x ≤ P.n) (short : U.n ≤ A.n+1) (e : Diff (P.take x) U U.n r)
    (z : Slot P Q a h (a+k*m) a) (hk : 0 < k) (le : k ≤ d) : Advance P Q := by
  have endX := w.cut.le
  rw [take_n] at endX
  have prod := Nat.mul_le_mul_right m le
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : a+k*m ≤ x)
  have g := z.keep t
  rw [←ht] at g
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le le
  have f := w
  rw [hl] at f
  have v := f.trim g
  have mq := z.shortMark mp
  refine ⟨mq,?_,?_⟩
  · have lt := w.rise v b (by omega) short e
    have dff := lt.difference (by rw [take_n,take_n];omega)
    exact ((dff.leftExt (P.take_pre _)).rightExt (Q.take_pre _)).lex
  rw [ht] at w
  exact z.series mp mq t (by have := z.size;omega) (.inl ⟨rfl,rfl⟩) w v b

namespace GateSource
theorem delete (w : GateSource P x Y C G d) (hs : G.top=1)
    (hk : 0 < k) (le : k ≤ d) (cut : Wall P (G.root-1) (G.root-1+k*G.w)) :
    Advance P (P.lop (G.root-1) (G.root-1+k*G.w)) := by
  obtain ⟨_,e⟩ := w.rowDiff hs
  exact (w.rowSeries hs).trim_rank (w.rowSibling hs) w.mp w.le (w.rowShort hs)
    e (cut.lop w.mp) hk le

theorem low (w : GateSource P x Y C G d) (hs : G.top=1) (cut : Wall P G.root x)
    (cap : Capped P G.root 1 x) :
    Advance P (P.stitch (P.rowFront x G d) x) := by
  let U := P.rowFront x G d
  have b := w.rowSibling hs
  have f := w.rowSeries hs
  have ha := w.stage.live.pos
  have he : G.root-1+1=G.root := by omega
  have hu : G.root ≤ U.n := by have := b.y.pos;unfold U;omega
  have slot := (cut.detached w.mp cap).slot hu (by
    intro i r hi
    rcases hi with l|⟨eq,e⟩
    · rw [←common_initial f.cut.common (by omega : i ≤ G.root-1),P.take_p
        (by have := w.anchor;omega : i ≤ x)]
    subst i
    by_cases zero : r=0
    · rw [zero,base,base]
    have t := b.first
    rw [he,drop_p w.stage.live.lt] at t
    rw [show r=1 by omega,←t,w.prior w.stage.live.lt])
  obtain ⟨r,dif⟩ := w.rowDiff hs
  have q : Exchange P (P.stitch U x) U G.root 1 x :=
    ⟨slot,w.mp,b.mark,P.stitch_pre _ _,r,dif.leftExt (P.take_pre _)⟩
  refine ⟨q.mq,q.lex,?_⟩
  apply slot.series w.mp q.mq 0 q.ge (.inr ⟨he.symm,rfl⟩) f _ b (l := 0)
  rw [Nat.add_zero,q.pre.take_eq]
  exact Series.empty (by omega) _ f.strip.width

end GateSource
end BM.Table
