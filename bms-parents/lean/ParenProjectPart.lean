import ParenProjectLocal
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


structure ProjectPart (P Q : Table h) (x : Nat) (Y Z U C G : Table h) (d : Nat) : Prop
    extends GateSource P x Y C G d where
  projected : Projection Z U C G d
  fallZ : Fall (P.take x) Z
  place : Pre U Q
  shape : ProjectLocal P x U G d

theorem Casting.part (w : Casting P x Y Z C G d p f) :
    ProjectPart P (P.stitch (Z.quotient G d) p) x Y Z (Z.quotient G d) C G d :=
  ⟨w.toGateSource,w.view,w.trail,w.slot.pre,w.localQ⟩

theorem Pooling.part (w : Pooling P x Y Z C G d f) :
    ProjectPart P (P.stitch (P.rowFront x G d) x) x Y (P.take x) (P.rowFront x G d) C G d :=
  ⟨w.toGateSource,w.rowView w.row,.refl _,P.stitch_pre _ _,w.rowLocal w.row⟩

namespace ProjectPart
variable (w : ProjectPart P Q x Y Z U C G d)
include w

theorem width : U.n+d*G.w=x := by
  rw [w.projected.width,w.fallZ.size,w.len]
  have := w.endV;omega

theorem an : G.root≤U.n := w.projected.extent.1
theorem ux : U.n<x := by have := w.width;have := Nat.mul_pos w.stage.pos w.stage.live.wpos;omega
theorem beforeEnd (l : y<U.n) (r : Nat) : U.p y r=P.p y r := by
  have g := Nat.lt_trans l w.ux
  rw [w.projected.past l,w.fallZ.old (by rw [w.len];exact g : y<(P.take x).n),
    P.take_p (Nat.le_of_lt g)]

theorem oldRoot (l : Safe G.root G.top r y) : U.p y r=P.p y r := by
  have g := Nat.lt_of_le_of_lt l.le w.anchor
  rw [w.projected.fix l,w.fallZ.old (by rw [w.len];exact g : y<(P.take x).n),
    P.take_p (Nat.le_of_lt g)]

theorem block (hi : 0<i) (ia : i≤G.root)
    (line : ∀ ⦃y⦄, i<y → y≤G.root → i≤P.p y 1)
    (tip : HighTest U i 0 U.n) (sc : i<U.n → Screen Q i U.n) : LocalBlock Q i U.n := by
  have n := Nat.le_trans ia w.an
  have g (y : Nat) (iy : i<y) (yn : y≤U.n) : i≤U.p y 1 := by
    rcases Nat.lt_or_ge G.root y with h|h
    · exact Nat.le_trans ia (w.projected.line h yn)
    rw [w.oldRoot (.of_le h w.stage.live)];exact line iy h
  have b : LocalBlock U i U.n := by
    refine ⟨hi,n,Nat.le_refl _,fun _ => g _,fun _ _ h => w.shape.sound.first h,?_,?_⟩
    · intro y j r ij jy yn hr l c
      rcases Nat.eq_or_lt_of_le yn with e|e
      · subst y;exact tip ij jy hr (Nat.zero_le _) l c
      exact (w.projected.before e 0).high hr (Nat.zero_le _) l jy c
    intro l
    have e := sc l l
    rw [w.place.take_eq] at e
    rw [(Pre.refl U).take_eq]
    exact e
  exact b.copy (by rw [w.place.take_eq,(Pre.refl U).take_eq])

theorem calm (z : Calm P i x) (y0 : y≤U.n) : Calm Q i y := by
  apply Calm.pre _ w.place y0
  rcases Nat.eq_or_lt_of_le y0 with e|e
  · subst y;exact w.shape.sound.calm (Nat.le_refl _) (w.shape.test w.toGateSource z.test)
  exact w.projected.before e i
end ProjectPart

end BM.Table
