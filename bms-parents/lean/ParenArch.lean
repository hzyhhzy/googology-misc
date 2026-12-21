import ParenHinge
/-!
The hybrid table has the old left prefix and the new right
copy. Its seam at the control row can now differ on the two
sides. The path through the old root is the bridge at this seam.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat}

structure Arch (P Q : Table h) (a s p q : Nat) : Prop extends Hinge P Q a s p q where
  nonempty : q < Q.n
  liveQ : Q.Live
  markQ : Q.Marked
  safe : Safe a s Q.top Q.root

namespace Arch

theorem liveP (e : Arch P Q a s p q) : P.Live := e.toHinge.live e.nonempty e.liveQ

theorem tops (e : Arch P Q a s p q) : P.top = Q.top := e.toHinge.top e.nonempty

theorem rootsEq (e : Arch P Q a s p q) : P.root = Q.root :=
  (e.toHinge.roots e.nonempty e.liveQ).symm.same (Nat.le_trans e.safe.le e.right) |>.1.symm

theorem widths (e : Arch P Q a s p q) : P.w+q = Q.w+p := by
  have := e.size
  have := e.liveP.root_w
  have := e.liveQ.root_w
  have := e.rootsEq
  omega

theorem short (e : Arch P Q a s p q) : Q.n < (P.blend Q).n := by
  rw [blend_n]
  have := e.liveP.lt
  have := e.liveQ.root_w
  have := e.rootsEq
  omega

theorem old (e : Arch P Q a s p q) (hi : i < Q.n) (r : Nat) :
    (P.blend Q).p i r = Q.p i r := by
  by_cases hi0 : i = 0
  · simp [hi0]
  by_cases hr : r = 0
  · simp [hr]
  by_cases hh : h < r
  · rw [Q.above hh,(P.blend Q).above hh]
  have lu := e.short
  rw [blend_n] at lu
  unfold blend
  rw [build_p (by omega) (by omega) (by omega)] <;> simp only [if_pos hi]
  exact Q.lt (by omega) _

theorem seam (e : Arch P Q a s p q) (r : Nat) :
    (P.blend Q).p Q.n r = if r < Q.top then Q.p Q.n r else P.p Q.root r := by
  have hm : 0 < Q.top := e.liveQ
  by_cases hr : r = 0
  · simp [hr,hm]
  by_cases hh : h < r
  · rw [Q.above hh,(P.blend Q).above hh,P.above hh,ite_self]
  have lu := e.short
  rw [blend_n] at lu
  unfold blend
  rw [build_p (by omega) (by omega) (by omega)] <;> simp only [Nat.lt_irrefl,if_false,if_true]
  split
  · exact Q.lt e.liveQ.npos _
  exact Nat.lt_trans (P.lt e.liveQ.pos _) e.liveQ.lt

theorem copy (e : Arch P Q a s p q) (hi : Q.root < i) (hi' : i ≤ P.n) (r : Nat) :
    (P.blend Q).p (i+Q.w) r = move Q.root Q.w (P.p i r) := by
  have hpos := e.liveQ.pos
  have hlen := e.liveQ.root_w
  have gt : Q.n < i+Q.w := by omega
  by_cases hr : r = 0
  · rw [hr,base,base,move_ge (by omega)]
    omega
  by_cases hh : h < r
  · rw [P.above hh,(P.blend Q).above hh,move_lt hpos]
  unfold blend
  rw [build_p (by omega) (by omega) (by omega)] <;>
    simp only [if_neg (Nat.not_lt.mpr (Nat.le_of_lt gt)),if_neg (Nat.ne_of_gt gt),
      Nat.add_sub_cancel]
  have := move_high Q.root Q.w (P.p i r)
  have := P.lt (by omega : 0 < i) r
  omega

theorem slide (e : Arch P Q a s p q) : Slide P (P.blend Q) Q.root Q.w Q.top := by
  have hu := e.liveQ.lt
  have hp := e.liveP.lt
  have he := e.rootsEq
  refine ⟨e.liveQ.pos,by omega,rfl,?_,?_,?_,fun hi hi' => e.copy hi hi'⟩
  · intro i r hf
    rw [e.old (by omega : i < Q.n)]
    exact (e.fixed (by
      have := e.safe
      unfold Safe at *
      omega : Safe a (s-1) r i)).symm
  · intro r hr
    rw [e.liveQ.root_w,e.seam,if_neg (by omega : ¬r < Q.top)]
  intro r hr
  rw [e.liveQ.root_w]
  apply Chain.step
  rw [e.seam,if_pos hr]
  exact (e.liveQ.root_chain e.markQ (Nat.le_of_lt hr)).same fun _ _ hi =>
    e.old (Nat.lt_of_le_of_lt hi (Q.lt e.liveQ.npos _)) _

theorem marked (e : Arch P Q a s p q) (hp : P.Marked) : (P.blend Q).Marked := by
  apply e.slide.marked hp
  rw [e.liveQ.root_w]
  intro i hi r
  rcases Nat.eq_or_lt_of_le hi with he|lt
  · subst i
    by_cases hr : r < Q.top
    · rw [e.seam,e.seam,if_pos hr]
      by_cases hh : r+1 < Q.top
      · rw [if_pos hh]
        exact (e.markQ _ (Nat.le_refl _) r).same fun _ _ hx =>
          e.old (Nat.lt_of_le_of_lt hx (Q.lt e.liveQ.npos _)) _
      rw [if_neg hh]
      apply Chain.trans (y := Q.root)
      · exact (e.liveQ.root_chain e.markQ (Nat.le_of_lt hr)).same fun _ _ hi =>
          e.old (Nat.lt_of_le_of_lt hi (Q.lt e.liveQ.npos _)) _
      have hm : Chain P r Q.root (P.p Q.root (r+1)) :=
        .step (hp _ (by rw [←e.rootsEq];exact Nat.le_of_lt e.liveP.lt) _)
      apply hm.same
      intro j _ hj
      have := e.safe
      rw [e.old (Nat.lt_of_le_of_lt hj e.liveQ.lt),e.fixed (by
        unfold Safe at *;have := e.liveQ.pos;omega : Safe a (s-1) r j)]
    rw [← e.liveQ.root_w]
    exact e.slide.head hp (by omega)
  rw [e.old lt,e.old lt]
  exact (e.markQ _ (Nat.le_of_lt lt) r).same fun _ _ hx =>
    e.old (Nat.lt_of_le_of_lt hx (Nat.lt_of_le_of_lt (Q.le _ _) lt)) _

theorem second (e : Arch P Q a s p q) :
    Hinge (P.blend Q) Q.turn (a+Q.w) s (p+Q.w) (q+Q.w) := by
  have ha := e.safe.le
  have hp := e.left
  have hq := e.right
  have h1 := e.le
  have h2 := e.ge
  have h3 := e.size
  have hn := e.liveQ.root_w
  refine ⟨by omega,by omega,by rw [blend_n];omega,by rw [turn_n];omega,
    by rw [blend_n,turn_n];omega,?_,?_⟩
  · intro x r hf
    have hs := hf.le
    unfold Safe at hf
    rcases Nat.lt_trichotomy x Q.n with lt|he|gt
    · rw [e.old lt,turn_old lt]
    · subst x
      rw [e.seam,e.liveQ.turn_seam,Table.seam,
        e.fixed (show Safe a (s-1) r Q.root by unfold Safe;have := e.liveQ.npos;omega)]
    let i := x-Q.w
    have hv : Q.root < i := by unfold i;omega
    have he : Safe a (s-1) r i := by
      have := e.liveQ.pos
      unfold Safe i
      omega
    have := he.le
    rw [show x=i+Q.w by unfold i;omega,e.copy hv (by omega),e.liveQ.turn_copy hv (by omega),
      e.fixed he]
  intro u hu hu' r hr
  rw [turn_n] at hu'
  rw [show p+Q.w+u=p+u+Q.w by omega,show q+Q.w+u=q+u+Q.w by omega,
    e.copy (by omega : Q.root < p+u) (by omega),
    e.liveQ.turn_copy (by omega : Q.root < q+u) (by omega)]
  exact (e.tail hu (by omega) r hr).outer_move hp hq ha e.liveQ.pos _

theorem first (e : Arch P Q a s p q) :
    Hinge P.turn (P.blend Q) a s p q := by
  have ha := e.safe.le
  have hp := e.left
  have hq := e.right
  have h1 := e.le
  have h2 := e.nonempty
  have h3 := e.size
  have hw := e.widths
  have hn := e.liveQ.root_w
  have hn' := e.liveP.root_w
  have hroot := e.rootsEq
  refine ⟨hp,hq,by rw [turn_n];omega,by rw [blend_n];omega,
    by rw [blend_n,turn_n];omega,?_,?_⟩
  · intro x r hf
    have := hf.le
    rw [turn_old (by omega : x < P.n),e.old (by omega : x < Q.n),e.fixed hf]
  intro u hu hu' r hr
  rw [blend_n] at hu'
  rcases Nat.lt_trichotomy (q+u) Q.n with lt|eq|gt
  · rw [turn_old (by omega : p+u < P.n),e.old lt]
    exact e.tail hu (by omega) r hr
  · rw [eq,show p+u=P.n by omega,e.liveP.turn_seam,e.seam,Table.seam,e.tops,hroot]
    by_cases tr : r < Q.top
    · rw [if_pos tr,if_pos tr]
      exact e.toHinge.last h2 hr
    rw [if_neg tr,if_neg tr]
    exact .fixed (.inl (Nat.lt_of_lt_of_le (P.lt e.liveQ.pos _) ha))
  let i := q+u-Q.w
  have hi : Q.root < i := by unfold i;omega
  have hi' : i ≤ P.n := by unfold i;omega
  rw [show p+u=i+P.w by unfold i;omega,show q+u=i+Q.w by unfold i;omega,
    e.liveP.turn_copy (by omega : P.root < i) hi',e.copy hi hi',hroot]
  by_cases cut : P.p i r < Q.root
  · rw [move_lt cut,move_lt cut]
    exact .fixed (.inl (Nat.lt_of_lt_of_le cut ha))
  rw [move_ge (by omega : Q.root ≤ P.p i r),move_ge (by omega : Q.root ≤ P.p i r)]
  exact .inr ⟨P.p i r+P.w-p,by omega,by omega,by omega⟩

end Arch

end BM.Table
