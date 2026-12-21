import ParenSource
/-!
Choose the exact seam witness at the head and the first
witness fitting the external-address test inside a block.
An internal grey projection can use the marked column itself.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

def selectColumn (Y C G : Table h) (d : Nat) :=
  if C.n=G.root+d*G.w then Y else Y.external C G.root

structure Pilot (Z C G : Table h) (d : Nat) : Prop where
  mode : (Stage Z C G d ∧ (G.root+d*G.w < C.n → Fits Z C G.root)) ∨
    ∃ r, Exterior Z C G d r

theorem Stage.pilot (w : Stage Y C G d) :
    Fall Y (Y.selectColumn C G d) ∧ Pilot (Y.selectColumn C G d) C G d := by
  unfold selectColumn
  split
  · exact ⟨.refl _,.mk (.inl ⟨w,fun h => False.elim (by omega)⟩)⟩
  have v := external_correct w.steps G.root
  exact ⟨v.first,.mk (.inl ⟨v.stage w,fun _ => v.fits⟩)⟩

namespace Pilot

theorem view (w : Pilot Z C G d) : Projection Z (Z.quotient G d) C G d := by
  rcases w.mode with ⟨p,_⟩|⟨_,b⟩
  · exact p.view
  exact b.view

theorem fit (w : Pilot Z C G d) (e : G.root+d*G.w < C.n) :
    Fits (Z.quotient G d) (C.quotient G d) G.root := by
  rcases w.mode with ⟨p,f⟩|⟨_,b⟩
  · exact (p.externalFit e (f e)).2
  exact .inr ⟨_,b.projected⟩

theorem head [R : Rank h] (w : Pilot Z C G d) (e : C.n=G.root+d*G.w) :
    Head Z (Z.quotient G d) G d := by
  rcases w.mode with ⟨p,_⟩|⟨_,b⟩
  · exact p.head e
  exact b.head e

theorem cycle (w : Pilot Z C G d) (e : G.root+d*G.w < C.n) (hs : 1 < G.top) :
    Cycle Z (Z.quotient G d) G d := by
  rcases w.mode with ⟨p,f⟩|⟨_,b⟩
  · exact p.cycle e hs (p.externalFit e (f e)).1
  exact b.cycle e

theorem last (w : Pilot Z C G d) (e : C.n=G.root+d*G.w) :
    Z.p Z.n 1=C.p C.n 1 := by
  have h := w.view
  have lt : 1 ≤ G.top := h.live
  rcases w.mode with ⟨p,_⟩|⟨_,b⟩
  · exact ((p.through e).2 _ lt).trans ((p.base.through e).2 _ lt).symm
  exact b.out.low _ (Nat.lt_of_le_of_lt lt (b.prevRow e))

theorem begins (w : Pilot Z C G d) (e : G.root+d*G.w < C.n) :
    G.root+d*G.w ≤ Z.p Z.n 1 := by
  rcases w.mode with ⟨p,_⟩|⟨r,b⟩
  · exact (p.deck e).first
  have h := (b.base.deck e).first
  have gt : 1 < r := by
    by_cases eq : r=1
    · have f := b.out.right;rw [eq] at f;omega
    have := b.out.row;omega
  rw [b.out.low _ gt]
  exact h

theorem closed [R : Rank h] (w : Pilot Z C G d)
    (slot : Slot P Q G.root G.top x (Z.quotient G d).n) (hs : 1 < G.top)
    (mp : P.Marked) (mq : Q.Marked) (eq : P.take x=Z)
    (pre : Pre (Z.quotient G d) Q) : P ≼ʳ Q := by
  rcases Nat.eq_or_lt_of_le w.view.left with e|e
  · apply slot.head mp mq (d := d)
    rw [eq,pre.take_eq];exact w.head e.symm
  apply slot.cycle mp mq (d := d)
  rw [eq,pre.take_eq];exact w.cycle e hs

end Pilot

structure Flight (P : Table h) (x : Nat) (Y Z C G : Table h) (d : Nat) : Prop
    extends GateSource P x Y C G d where
  pilot : Pilot Z C G d
  trail : Fall (P.take x) Z

theorem GateSource.normal (w : GateSource P x Y C G d) :
    Flight P x Y (Y.selectColumn C G d) C G d :=
  ⟨w,w.stage.pilot.2,w.via.trans w.stage.pilot.1⟩

namespace Flight
theorem view (w : Flight P x Y Z C G d) : Projection Z (Z.quotient G d) C G d :=
  w.pilot.view
theorem nz (w : Flight P x Y Z C G d) : Z.n=x := w.trail.size.trans w.len
theorem past (w : Flight P x Y Z C G d) (hi : i < x) (r : Nat) :
    Z.p i r=P.p i r := by
  rw [w.trail.old (by rw [w.len];exact hi : i < (P.take x).n),P.take_p (Nat.le_of_lt hi)]
theorem first_head (w : Flight P x Y Z C G d) (e : G.root+d*G.w=x) :
    Z.p x 1=P.p x 1 := by
  have h := w.nc.trans e.symm
  have lt : 1 ≤ G.top := w.stage.live
  have v := w.pilot.last h
  have a := ((w.stage.through h).2 _ lt).trans ((w.stage.base.through h).2 _ lt).symm
  rw [w.nz,←a,w.ny,w.one] at v;exact v
end Flight
end BM.Table
