import ParenSkipZone
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Incident.witness (z : Incident P i s u l) (h : Wall P i d) (dl : d<l) :
    ∃ y r, d<y ∧ y<l ∧ s<r ∧ P.p y r=i := by
  obtain ⟨y,r,k,l0,a,b⟩ := z.hit
  have c := z.earlier h dl
  have e : i≠0 := by rw [←z.back];exact P.at_control (Nat.ne_of_gt z.pos)
  have u := z.low
  by_cases eq : y=l
  · rw [eq,P.above_control (by omega : P.control l<r)] at b;omega
  exact ⟨y,r,by omega,by omega,a,b⟩

namespace SkipPatch
variable (w : SkipPatch P Q x b m u p q f)
include w

theorem oldWall (ib : i<b) (z : Wall Q i b) : Wall P i p := by
  have l := w.hinge.right
  apply (w.fringe.rightWall (u := 0) (by omega : i≤b-1)).mpr
  refine ⟨by omega,w.hinge.ge,?_⟩
  intro y a n h
  exact z.edge (by omega) n (w.hinge.flip.detached.safe a n (by omega) h).le

theorem noEnd (v : ExtraPart P Q x b m u q) (g : Bed P i t) (tb : t<b)
    (z : Incident Q i s d b) : False := by
  have it := g.base
  have bx := w.bx
  have wall := w.oldWall (by omega) z.right
  have e := Nat.le_antisymm w.px (w.pastWall (by omega) w.hinge.left wall)
  have c : Capped P i s p :=
    (w.fringe.rightCap (u := 0) (by omega : i≤b-1)).mpr
      (fun _ _ h => z.capped (by have := w.hinge.right;omega))
  rw [e] at wall c
  obtain ⟨hit,ctrl,old⟩ := w.cover e
  have eq := z.back
  rw [ctrl,hit] at eq
  have ts := prevWall_ge g.wall (by omega : t<x)
  obtain ⟨u0,cut⟩ := P.prevWall_spec (by omega : i<x) w.le
  have db : P.prevWall i x<b := Nat.lt_of_not_ge fun k =>
    Nat.not_le_of_lt u0 (w.pastWall (by omega) k cut)
  have cut' := w.fringe.retain (w.prov v) (by omega : P.prevWall i x≤b-1) cut
  obtain ⟨y,r,l,h,a,d⟩ := z.witness cut' db
  rw [←w.hinge.past h] at d
  have b0 := Incident.locate wall (by omega) z.high c (by rw [old,←ctrl];exact z.low)
    (by rw [old,w.edge,eq]) (by rw [old,←ctrl];exact z.pos)
    (fun no => no l (by have := w.le;omega) a d)
  have := w.underCalm (b0.calm g.watch ts u0 (Nat.le_refl _))
  omega

theorem inside (v : ExtraPart P Q x b m u q) (g : Bed P i t) (tb : t<b) :
    EndInside Q i t (b-1) q := by
  intro s d l _ z h lq
  by_cases e : l=b
  · subst l;exact False.elim (w.noEnd v g tb z)
  exact v.inside g.pos (by have := g.base;omega) z (by omega) lq

end SkipPatch

end BM.Table
