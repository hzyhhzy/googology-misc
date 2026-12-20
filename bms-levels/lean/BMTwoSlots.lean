import BMMix
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V : Table h}

namespace Outer

theorem second (e : Outer P Q a s p q) :
    Slot (P.blend Q) Q.turn (a+Q.w) s (p+Q.w) (q+Q.w) := by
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
        e.fixed (show Safe a s r Q.root by unfold Safe;have := e.liveQ.npos;omega)]
    let i := x-Q.w
    have hv : Q.root < i := by unfold i;omega
    have he : Safe a s r i := by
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

theorem first (e : Outer P Q a s p q) :
    Slot P.turn (P.blend Q) a s p q := by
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
      exact e.toSlot.last h2 hr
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

end Outer

end BM.Table
