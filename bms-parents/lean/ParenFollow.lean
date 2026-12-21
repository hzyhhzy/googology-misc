import ParenContext
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Replacement (P Y : Table h) (m u i : Nat) : Prop where
  before : Pre (P.capAt i m u) Y
  my : Y.Marked
  det : Detached Y u m i

theorem Route.shortReplacement (w : Route P m t u) (pt : P.Station m u i) (ui : u<i) :
    Replacement P (P.capAt i m u) m u i := by
  have c : Crown P i m u := w.ground.crown pt ui
  exact ⟨.refl _,c.mark,⟨Nat.le_of_lt ui,by rw [c.n];omega,fun _ _ hi hu => by rw [c.n] at hu;omega⟩⟩

namespace Piece
variable [R : Rank h] (w : Piece P m t u i P.n d y z s)
include w

theorem prolongSlot (ui : u<i) :
    Slot (P.actualTree m t u d z s) (P.prolong m t u d z s (P.capAt i m u)) u m (P.n-1) i := by
  have c : Crown P i m u := w.ground.crown w.src ui
  have a := w.trunk.detached.slot (by rw [c.n];omega : u≤(P.capAt i m u).n)
    (fun {_ _} h => by
      have l := h.le
      rw [c.prior (by omega),common_initial w.actualOld (by have := w.length;omega)])
  rw [c.n] at a;exact a

theorem replacement (ui : u<i) :
    Replacement P (P.prolong m t u d z s (P.capAt i m u)) m u i := by
  have c : Crown P i m u := w.ground.crown w.src ui
  have b := (P.actualTree m t u d z s).stitch_pre (P.capAt i m u) (P.n-1)
  have r := w.prolongSlot ui
  have f := b.take_eq
  rw [c.n] at f
  exact ⟨b,r.flip.marked w.trunk.mx (by unfold prolong;rw [f];exact c.mark),r.flip.detached⟩

theorem prolongPair (v : Context P X m t u i) :
    Hinge (P.prolong m t u d z s (P.capAt i m u))
      (P.prolong m t u d z s (P.capAt P.n m u)) i m i P.n := by
  have c := v.live
  have b := v.endCap
  have z0 := w.lt
  have f : ∀ ⦃j r⦄, Safe i (m-1) r j → (P.capAt i m u).p j r=P.p j r :=
    fun {_ _} h => (v.same h).trans (v.eq (by have := h.le;omega))
  have e : Hinge (P.capAt i m u) (P.capAt P.n m u) i m
      (P.capAt i m u).n (P.capAt P.n m u).n :=
    .empty (Nat.le_of_eq c.n.symm) (by rw [b.n];omega) (fun {_ _} h =>
      (f h).trans (b.prior (by have := h.le;omega) _).symm)
  have r := e.tailPair (w.trunk.detached.later v.ui (by omega : i≤P.n-1) m) (by
    intro j r h
    have := h.le
    rw [f h,common_initial w.actualOld (by omega : j≤P.n-1)])
  rw [c.n,b.n] at r;exact r

end Piece

namespace Context
variable (ctx : Context P X m t u i) (rep : Replacement P Y m u i)
include ctx rep
theorem change : Hinge X (X.stitch Y P.n) i m P.n Y.n := by
  have c := ctx.live
  exact ctx.det.hinge (Nat.le_trans (Nat.le_of_eq c.n.symm) rep.before.le)
    (fun {_ _} h => (rep.before.eq (by rw [c.n];exact h.le) _).symm.trans (ctx.same h))

theorem marked : (X.stitch Y P.n).Marked := by
  have c := ctx.live
  have e := ctx.change rep
  have b := rep.before.trans (X.stitch_pre Y P.n)
  apply e.flip.prolong _ ctx.mx (X.stitch_pre Y _) rfl rep.my
  have y := c.oldBack ctx.ord ctx.pt.2.2
  rw [c.n] at y
  rw [←b.eq (Nat.le_of_eq c.n.symm),ctx.eq ctx.lastLt]
  exact y.pre b (Nat.le_trans (Table.le _ _ _) (Nat.le_of_eq c.n.symm))
end Context

end BM.Table
