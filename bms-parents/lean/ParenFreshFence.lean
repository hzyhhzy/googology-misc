import ParenFenceBounds
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Fence
variable (w : Fence P Q a t l)
include w

theorem controlEnd : Q.control (l+1)=(P.take l).top :=
  (w.control w.lt w.le).trans (control_take P w.le).symm

theorem quiet : Forbidden Q (a+1) (a+1) (l+1) := by
  have h := w.lt
  refine ⟨w.slot.flip.detached.wall.mono (by omega) (by omega),by omega,w.beyond,?_⟩
  intro y r ay yl hr lo hi
  rw [w.low (Nat.zero_lt_succ 0) w.row] at lo ⊢
  refine ⟨by omega,.inr ?_⟩
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (by omega : 1≤y)
  rw [Nat.add_comm] at hz
  subst y
  have hit : Q.p (z+1) r=a := by omega
  rcases Nat.eq_or_lt_of_le (by omega : z≤l) with e|e
  · subst z
    rw [w.last hr] at hit
    split at hit
    · rename_i b;exact ⟨rfl,w.controlEnd.trans b.1.symm⟩
    unfold move at hit;split at hit <;> omega
  rw [w.inner (by omega) e hr] at hit
  unfold move at hit;split at hit <;> omega

theorem notShort (pos : 0<Q.control (l+1)) (sm : Q.control (l+1)<t+1) :
    Q.p (l+1) (Q.control (l+1))≠a+1 := by
  intro hit
  have e := w.fromAbove w.lt w.le pos hit
  have v : (P.take l).Live := by rw [Live,←w.controlEnd];exact pos
  have q : (P.take l).Except a t := by
    refine ⟨?_,by rw [←w.controlEnd];omega⟩
    rw [v.root_eq,←w.controlEnd,show (P.take l).n=l from Nat.min_eq_left w.le,
      P.take_p (Nat.le_refl _),e]
  rw [w.last pos,if_pos ⟨w.controlEnd,q⟩] at hit;omega

theorem fresh (max : P.incoming a=t+1) : Seeded Q (a+1) := by
  obtain ⟨d,b,z⟩ := w.data
  have l0 : (P.take l).n=l := Nat.min_eq_left w.le
  have ad := z.left
  have db := z.right
  have bl := z.endB
  have h := z.high
  have v := z.tree
  rw [l0] at bl v
  rw [P.take_p bl] at h
  have s : Span P d l := by
    refine ⟨v.lt,w.le,?_⟩
    intro i di il
    obtain ⟨j,c,m,a,b⟩ := v.cross di il
    rw [P.take_p m] at a b;exact ⟨j,c,m,a,b⟩
  have e := w.low (Nat.zero_lt_succ 0) w.row
  exact .inr ⟨t+1,d+1,b+1,l+1,by have := w.row;omega,by rw [e];exact w.pos,
    fun _ h l => (w.low h (by omega)).trans e.symm,w.freshUpper max,by omega,
    w.carrySpan s ad,by omega,by omega,w.throughTip (by omega) bl (by omega) h,w.quiet,
    fun p l => w.notShort p l⟩
end Fence

end BM.Table
