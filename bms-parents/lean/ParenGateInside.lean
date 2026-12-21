import ParenGateStable
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace GatePatch
variable (w : GatePatch P Q x Y Z U C G d p f)
include w

theorem oldControl (s0 : Slide U (P.take x) G.root (d*G.w) G.top) (hi : 0<i)
    (ia : i<G.root) (z : Incident Q i s a U.n) :
    P.control x=Q.control U.n ∧ P.p x (P.control x)=i := by
  let r := Q.control U.n
  have gt : U.n=G.root → G.top≤r := by
    intro h
    obtain ⟨j,g,d⟩ := w.startRise h
    have l := d.lt
    rw [←h] at l
    exact Nat.le_of_not_gt fun e => by
      rw [Q.above_control (by unfold r at e;omega : Q.control U.n<j)] at l;omega
  have hit : U.p U.n r=i := (w.place.eq (Nat.le_refl _) _).trans z.back
  have e (k : Nat) (h : r≤k) : P.p x k=Q.p U.n k := by
    have v := s0.transmit w.projected.fresh (show 0<r from z.pos) (show 0<U.p U.n r by omega)
      (by omega) gt h
    rw [w.len,P.take_p (Nat.le_refl _),w.place.eq (Nat.le_refl _)] at v
    exact v.symm
  have back : P.p x r=i := (e r (Nat.le_refl _)).trans z.back
  have eq : P.control x=r := P.control_unique (.inr (by omega))
    (fun j h => (e j (Nat.le_of_lt h)).trans (Q.above_control h))
  exact ⟨eq,by rw [eq];exact back⟩

theorem restore (s0 : Slide U (P.take x) G.root (d*G.w) G.top)
    (z : Bed P i t) (ta : t<G.root) (g : Incident Q i s a U.n) : Calm P i x := by
  have ia := Nat.lt_of_le_of_lt z.base ta
  have h : Wall P i p := (w.fringe.rightWall (u := 0) (by omega : i≤G.root-1)).mpr g.right
  have e : p=x := Nat.le_antisymm w.px (w.past ia w.slot.left h)
  have c : Capped P i s p :=
    (w.fringe.rightCap (u := 0) (by omega : i≤G.root-1)).mpr g.capped
  rw [e] at h c
  have ax := w.anchor;have au := w.an
  obtain ⟨d0,cut⟩ := P.prevWall_spec (by omega : i<x) w.le
  have low := prevWall_ge z.wall (by omega : t<x)
  have ad : P.prevWall i x<G.root := Nat.lt_of_not_ge (fun u =>
    Nat.not_le_of_lt d0 (w.past ia u cut))
  have f := w.fringe.retain w.prov (by omega : P.prevWall i x≤G.root-1) cut
  obtain ⟨y,r,dy,yn,hr,hit⟩ := g.witness f (by omega)
  rw [←w.kept yn] at hit
  obtain ⟨k,b⟩ := w.oldControl s0 z.pos ia g
  have h0 := Incident.locate h (by omega) g.high c (by rw [k];exact g.low)
    b (by rw [k];exact g.pos) (fun no => no dy
      (by have := w.ux;have := w.le;omega) hr hit)
  exact h0.calm z.watch low d0 (Nat.le_refl _)

theorem inside (z : Bed P i t) (ta : t<G.root) :
    EndInside Q i t (G.root-1) U.n := by
  rcases w.shape.kind with o|g
  · exact .ordinary (by rw [w.place.take_eq];exact o)
  intro s u l _ a _ n
  rcases Nat.eq_or_lt_of_le n with e|e
  · subst l
    exact Calm.interior (fun _ _ h => w.calm (w.restore g z ta a) h)
  exact Calm.interior (fun _ _ h => (w.projected.before (Nat.lt_of_le_of_lt h e) i).pre w.place
    (Nat.le_trans h (Nat.le_of_lt e)))

theorem beforeBed (z : Bed P i t) (ta : t<G.root) : Bed Q i t :=
  (w.history z ta).upstream w.prov (w.toFocus.prior (by have := w.anchor;omega)) z
    (w.zone z ta) (w.inside z ta) (w.after z ta)

end GatePatch

end BM.Table
