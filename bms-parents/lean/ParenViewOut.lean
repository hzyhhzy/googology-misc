import ParenView
/-!
At an external address the marked suffix fits without
changing the first internal control.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

theorem quotient_past (P G : Table h) (d : Nat) (hi : i < (P.quotient G d).n) (r : Nat) :
    (P.quotient G d).p i r = P.p i r := by
  rw [quotient] at hi ⊢
  split at hi <;> rename_i h0
  · rw [if_pos h0]
    rw [raise_n] at hi;exact P.raise_past hi _ _
  rw [if_neg h0]
  exact P.project_past hi _

theorem quotient_fixed (P G : Table h) (d : Nat) (le : G.root+d*G.w ≤ P.n)
    (pos : 0 < G.root) (hi : Safe G.root G.top r i) :
    (P.quotient G d).p i r = P.p i r := by
  have e := hi.le
  rw [quotient]
  split
  · exact P.raise_fixed e (fun eq => hi.limit (by omega) eq)
  exact P.project_past (by rw [project_n,Nat.add_sub_cancel_left];omega) _

theorem Fall.viewCommon (f : Fall Z C) (w : Orbit C G d)
    (slide : Slide (Z.quotient G d) Z G.root (d*G.w) G.top) :
    Common (Z.quotient G d) (C.quotient G d) := by
  have l := f.size
  have n := slide.len
  refine ⟨by rw [w.base.width];omega,?_⟩
  intro i hi r
  rw [Z.quotient_past G d hi,w.base.past (by rw [w.base.width];omega : i < (C.quotient G d).n),
    f.old (by omega : i < Z.n)]

namespace Exterior

theorem twin (w : Exterior Z C G d r) :
    TwinView Z C (Z.quotient G d) (C.quotient G d) G.root (d*G.w) G.top := by
  refine ⟨w.slide,?_,w.down,w.down.viewCommon w.toOrbit w.slide,?_⟩
  · rcases Nat.eq_or_lt_of_le w.left with h|h
    · rw [w.base.front h.symm];exact w.base.head_slide h.symm
    rw [w.base.body h];exact (Common.refl _).project_slide (w.base.deck h) (w.clear h)
  intro eq i hi
  have n := w.slide.len
  rw [w.n,eq] at n
  exact w.out.low _ (Nat.lt_trans hi (w.prevRow n))

theorem view (w : Exterior Z C G d r) : Projection Z (Z.quotient G d) C G d :=
  ⟨w.toOrbit,w.mark,w.down,w.slide.source_mark w.mark,w.twin.agree,w.twin.above,
    fun {_ _} hi => Z.quotient_fixed _ _ (by rw [w.n];exact w.left) w.live.pos hi,
    w.slide.image⟩

theorem projected (w : Exterior Z C G d r) :
    OutAt (Z.quotient G d) (C.quotient G d) G.root r := by
  apply w.twin.out w.out
  intro e
  have n := w.slide.len
  rw [w.n,e] at n
  exact Nat.le_of_lt (w.prevRow n)

theorem under (w : Exterior Z C G d r) : (Z.quotient G d).root < G.root := by
  have p := w.projected
  have i : r ≤ (Z.quotient G d).top := by
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.ne_of_gt p.src (top_zero lt)
  exact Nat.lt_of_le_of_lt (w.view.liveQ.root_le w.view.fresh i) p.left

end Exterior
end BM.Table
