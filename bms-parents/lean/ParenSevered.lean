import ParenSkipState
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- The short tree before renaming external parents. It is a prefix
of the original capped at the chosen position, beyond the old anchor. -/
structure Severed (P A : Table h) (b z s : Nat) : Prop where
  c : Crown P z s b
  tall : 1<s
  eq : A=P.capAt z s b
  ord : A.Ordinary
  std : A.drop.Standard
  era : Ordered (A.erase s) 0

theorem Severed.make (d : Crown Y z s b) (tall : 1<s) (st : Y.Standard)
    (path : Chain Y s (Y.p z (s-1)) b) : Severed Y (Y.capAt z s b) b z s := by
  refine ⟨d,tall,rfl,d.plain st.ordinary path,by rw [d.dropPre];exact st.take _,?_⟩
  have h : Common (Y.capAt z s b) (Y.take z) := by
    refine ⟨d.n.trans d.nt.symm,?_⟩
    intro j l r
    rw [d.n] at l
    rw [d.prior l,Y.take_p (Nat.le_of_lt l)]
  rw [erase_eq h d.row (by
    intro r hr
    rw [d.n,d.nt,d.beforeRow hr,Y.take_p (Nat.le_refl _)])]
  exact (st.take _).good.order.erase d.row

namespace Severed
variable (w : Severed P A b z s)
include w

theorem length : A.n=z := by rw [w.eq,w.c.n]
theorem early (l : y<z) (r : Nat) : A.p y r=P.p y r := by rw [w.eq,w.c.prior l]
theorem below (h : r<s) : A.p z r=P.p z r := by rw [w.eq,w.c.beforeRow h]
theorem hit : A.p z s=b := by rw [w.eq,w.c.hit]
theorem above (l : s<r) : A.p z r=0 := by rw [w.eq,w.c.above l]
theorem ctrl : A.control z=s := by
  rw [←w.length,w.eq];exact w.c.top

theorem first (yz : y≤z) : A.p y 1=P.p y 1 := by
  rcases Nat.eq_or_lt_of_le yz with e|e
  · rw [e,w.below w.tall]
  exact w.early e _

theorem endScreen (bi : b<i) : Screen A i z := by
  intro _
  have a := w.length
  rw [←a,(Pre.refl A).take_eq]
  refine ⟨w.std.good.order.raise (Nat.zero_le _),.inr ⟨s,w.c.row,?_,?_,
    w.era.raise (Nat.zero_le _)⟩⟩
  · rw [a,w.hit];exact w.c.pos
  rw [a,w.hit];exact bi

end Severed

end BM.Table
