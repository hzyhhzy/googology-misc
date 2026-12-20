import BMSlide
/-!
For a cut before the edited region the hybrid table uses Q before the
seam and a copy of P after it. The seam inherits its high rows from P.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V : Table h}

def blend (P Q : Table h) := build h (P.n+Q.w) fun x r =>
  if x < Q.n then Q.p x r else if x = Q.n then
    if r < Q.top then Q.p Q.n r else P.p Q.root r
  else move Q.root Q.w (P.p (x-Q.w) r)

@[simp] theorem blend_n (P Q : Table h) : (P.blend Q).n = P.n+Q.w := rfl

structure Outer (P Q : Table h) (a s p q : Nat) : Prop extends Slot P Q a s p q where
  nonempty : q < Q.n
  liveQ : Q.Live
  markQ : Q.Marked
  safe : Safe a s Q.top Q.root

namespace Outer

theorem liveP (e : Outer P Q a s p q) : P.Live := e.toSlot.live e.nonempty e.liveQ

theorem tops (e : Outer P Q a s p q) : P.top = Q.top := e.toSlot.top e.nonempty

theorem rootsEq (e : Outer P Q a s p q) : P.root = Q.root :=
  (e.toSlot.roots e.nonempty e.liveQ).symm.same (Nat.le_trans e.safe.le e.right) |>.1.symm

theorem widths (e : Outer P Q a s p q) : P.w+q = Q.w+p := by
  have := e.size
  have := e.liveP.root_w
  have := e.liveQ.root_w
  have := e.rootsEq
  omega

theorem short (e : Outer P Q a s p q) : Q.n < (P.blend Q).n := by
  rw [blend_n]
  have := e.liveP.lt
  have := e.liveQ.root_w
  have := e.rootsEq
  omega

theorem old (e : Outer P Q a s p q) (hi : i < Q.n) (r : Nat) :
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

theorem seam (e : Outer P Q a s p q) (r : Nat) :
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

theorem low (e : Outer P Q a s p q) (hr : r ≤ Q.top) :
    (P.blend Q).p Q.n r = Q.turn.p Q.n r := by
  rw [e.seam,e.liveQ.turn_seam,Table.seam,e.fixed (e.safe.lower hr)]

theorem copy (e : Outer P Q a s p q) (hi : Q.root < i) (hi' : i ≤ P.n) (r : Nat) :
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

theorem slide (e : Outer P Q a s p q) : Slide P (P.blend Q) Q.root Q.w Q.top := by
  have hu := e.liveQ.lt
  have hp := e.liveP.lt
  have he := e.rootsEq
  refine ⟨e.liveQ.pos,by omega,rfl,?_,?_,?_,fun hi hi' => e.copy hi hi'⟩
  · intro i r hf
    rw [e.old (by omega : i < Q.n)]
    exact (e.fixed (by
      have := e.safe
      unfold Safe at *
      omega : Safe a s r i)).symm
  · intro r hr
    rw [e.liveQ.root_w,e.seam,if_neg (by omega : ¬r < Q.top)]
  intro r hr
  rw [e.liveQ.root_w]
  apply Chain.step
  rw [e.seam,if_pos hr]
  exact (e.liveQ.root_chain e.markQ (Nat.le_of_lt hr)).same fun _ _ hi =>
    e.old (Nat.lt_of_le_of_lt hi (Q.lt e.liveQ.npos _)) _

theorem marked (e : Outer P Q a s p q) (hp : P.Marked) : (P.blend Q).Marked := by
  apply e.slide.marked hp
  rw [e.liveQ.root_w]
  intro i hi r
  rcases Nat.eq_or_lt_of_le hi with he|lt
  · subst i
    by_cases hr : r < Q.top
    · rw [e.low (Nat.le_of_lt hr),e.low hr]
      have c := e.markQ.turn e.liveQ Q.n (by rw [turn_n];omega) r
      exact c.same fun _ _ hx => by
        have hx' := Nat.lt_of_le_of_lt hx (Q.turn.lt e.liveQ.npos _)
        rw [e.old hx',turn_old hx']
    rw [← e.liveQ.root_w]
    exact e.slide.head hp (by omega)
  rw [e.old lt,e.old lt]
  exact (e.markQ _ (Nat.le_of_lt lt) r).same fun _ _ hx =>
    e.old (Nat.lt_of_le_of_lt hx (Nat.lt_of_le_of_lt (Q.le _ _) lt)) _

end Outer
end BM.Table
