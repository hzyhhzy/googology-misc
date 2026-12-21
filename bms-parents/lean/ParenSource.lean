import ParenViewClosed
/-!
The earlier prefix ends at x. Its last column may be
replaced by an ordinary witness on the same-width descent.
All first-row paths through x are unchanged.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

structure GateSource (P : Table h) (x : Nat) (Y C G : Table h) (d : Nat) : Prop
    extends Focus P x where
  stage : Stage Y C G d
  via : Fall (P.take x) Y
  one : Y.p x 1=P.p x 1

def maker (Y : Table h) := Y.critical.lower.run.2

namespace GateSource

theorem build [R : Rank h] (f : Focus P x) (via : Fall (P.take x) Y)
    (one : Y.p x 1=P.p x 1) (o : Y.Ordinary) (bad : ¬Y.Standard) :
    GateSource P x Y Y.critical Y.maker (Y.critical.copies Y.maker) := by
  have good := f.drop
  rw [←via.drop] at good
  obtain ⟨a,c⟩ := critical_spec good bad
  exact ⟨f,⟨Orbit.find c (a.plain o) c.gate,o,a⟩,via,one⟩

theorem ny (w : GateSource P x Y C G d) : Y.n=x := w.via.size.trans w.len
theorem nc (w : GateSource P x Y C G d) : C.n=x := w.stage.n.symm.trans w.ny
theorem anchor (w : GateSource P x Y C G d) : G.root < x := by
  rw [←w.nc];exact Nat.lt_of_lt_of_le w.stage.lt w.stage.left
theorem endV (w : GateSource P x Y C G d) : G.root+d*G.w ≤ x := by
  rw [←w.nc];exact w.stage.left
theorem old (w : GateSource P x Y C G d) (hi : i < x) (r : Nat) : Y.p i r=P.p i r := by
  rw [w.via.old (by rw [w.len];exact hi : i < (P.take x).n),P.take_p (Nat.le_of_lt hi)]
theorem first (w : GateSource P x Y C G d) (hi : i ≤ x) : Y.p i 1=P.p i 1 := by
  rcases Nat.eq_or_lt_of_le hi with e|l
  · rw [e];exact w.one
  exact w.old l _
theorem prior (w : GateSource P x Y C G d) (hi : i < G.n) (r : Nat) : P.p i r=G.p i r := by
  have := w.stage.le
  have := w.endV
  rw [←w.old (by omega : i < x),w.stage.prior hi]

theorem nearest (w : GateSource P x Y C G d) : Nearby P x 1 := by
  have e := w.stage.input.nearby (Nat.le_of_eq w.ny.symm) (Nat.succ_pos 0)
  rw [Nearby,base,w.one] at e
  rw [Nearby,base]
  exact e.same fun _ _ hi => (w.first (by omega)).symm

theorem toCopy (w : GateSource P x Y C G d) : Chain P 1 x (G.root+d*G.w) := by
  have c := w.stage.trailTo
  rw [w.ny] at c
  exact c.same fun _ _ h => (w.first h).symm

theorem toGate (w : GateSource P x Y C G d) (hs : 1 < G.top) : Chain P 1 x G.n := by
  have c := w.stage.trailTo.trans (w.stage.nextHead hs)
  rw [w.ny] at c
  exact c.same fun _ _ h => (w.first h).symm

theorem toAnchor (w : GateSource P x Y C G d) (hs : 1 < G.top) : Chain P 1 x G.root := by
  have c := w.stage.trailTo.trans (w.stage.escape hs)
  rw [w.ny] at c
  exact c.same fun _ _ h => (w.first h).symm

theorem bound (w : GateSource P x Y C G d) (z : Segment P G.root x p l) :
    p < G.root+d*G.w := Nat.lt_of_not_ge fun h =>
  z.left.stop z.gt w.le w.stage.lt h w.toCopy

theorem inner (w : GateSource P x Y C G d) (z : Segment P G.root x p l)
    (hs : 1 < G.top) : p < G.n := Nat.lt_of_not_ge fun h =>
  z.left.stop z.gt w.le w.stage.live.lt h (w.toGate hs)

theorem beginG (w : GateSource P x Y C G d) (h : p < G.n) : P.take p=G.take p :=
  take_same _ (by have := w.stage.le;have := w.le;have := w.endV;omega)
    (Nat.le_of_lt h) (fun _ hi => w.prior (Nat.lt_of_le_of_lt hi h))

end GateSource
end BM.Table
