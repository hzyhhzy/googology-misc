import ParenSkipAfter
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

theorem Layout.recolor (w : Layout Q q g H) (eq : ∀ ⦃i⦄, 0<i → i≤q → H i=F i) :
    Layout Q q g F := by
  refine ⟨w.house,w.closed,?_,?_⟩
  · intro i j hi l n b
    rw [←eq hi (by omega),←eq (by omega : 0<j) n]
    exact w.block hi l n b
  intro i j hi l n b e
  rw [←eq hi (by omega),←eq (by omega : 0<j) n] at e
  exact w.aux hi l n b e

namespace SkipPatch
variable (w : SkipPatch P Q x b m u p q f)
include w

theorem front (v : ExtraPart P Q x b m u q) (old : MarkedState P f c' N) :
    Layout Q b (setBlock f b b) c' := by
  have e := w.startAt
  have z : Layout Q (b-1) f c' := by
    apply Layout.unchanged old (by have := w.crown.le;omega) e
    · intro i hi n _ o
      exact w.beforeBed v o (by have := e hi n;have := w.bn;omega)
    intro i hi n
    exact w.fringe.earlyAux (w.prov v) hi n
  apply (z.append (w.leaf v) (c := c' b) (fun _ hi l =>
    old.palette.start w.bn w.crown.le e w.rootUsed hi l)).recolor
  intro i _ n
  rw [setBlock]
  split
  · rfl
  rw [show i=b by omega]

theorem cleared (z : Tended P f) : ClearAt f p := z.clear w.cut (fun _ => w.fp)

end SkipPatch

theorem SkipPatch.state (w : SkipPatch P Q x b m u p b f) (old : MarkedState P f c' N) :
    InBounds Q N :=
  w.hinge.parallel.reuse old w.mq (w.cleared old.tended) (w.front .empty old)
    (.still w.hinge.left) (fun _ _ _ => rfl)

namespace FreeSkip
variable (w : FreeSkip P x b m u f)
include w

theorem fp (eq : p=P.prevWall b x) : f b≤p :=
  eq.symm ▸ prevWall_ge (w.endAt w.bn w.crown.le) w.free

theorem activeState (old : MarkedState P f c' N) (z : Segment P b x p l)
    (a : x<l ∨ m<(P.take x).top) (eq : p=P.prevWall b x) : InBounds (P.aim b m u p) N := by
  have v := w.aimed z (by rw [eq];exact w.capped)
  have e : ¬Wall P b x ∨ m<P.control x := by
    rw [control_take P w.le] at a
    exact a.imp_left fun h s => Nat.not_le_of_lt h (z.twig.force s z.left.base z.gt)
  exact (show SkipPatch P _ x b m u p b f from
    ⟨w,v.toHinge,v.mq,z.left,w.fp eq,Nat.le_of_lt z.gt,
      .inl ⟨v.toU,fun _ => v.clear _,.inr ⟨rfl,z.gt,e⟩⟩⟩).state old

theorem directState (old : MarkedState P f c' N) (z : Segment P b x p x)
    (ht : (P.take x).top=m) : InBounds (P.aim b m u x) N := by
  have c := w.gate w.ub w.bx w.xb w.low
  have d := z.right.detached w.mp (s := m) (fun _ _ h => c (Nat.lt_trans w.free h))
  have v := d.aimed w.mp w.low w.ub w.crown.row w.hh w.bu w.back
  rw [control_take P w.le] at ht
  exact (show SkipPatch P _ x b m u x b f from
    ⟨w,v.toHinge,v.mq,z.right,Nat.le_of_lt w.free,Nat.le_refl _,
      .inl ⟨v.toU,fun _ => v.clear _,.inl ⟨rfl,ht⟩⟩⟩).state old

theorem higherState (old : MarkedState P f c' N) (z : Segment P b x p x)
    (d : Landing P x b m u t) (k : t=P.land b m u) (n : P.inheritAt b m t≠P.take b)
    (eq : p=P.prevWall b x) : InBounds (P.stitch (P.inheritAt b m t) p) N := by
  have v := d.target.attach (w.toFocus.prior w.bx) d.clear
    (z.left.detached w.mp (by rw [eq];exact w.capped))
  have c : SkipPatch P (P.stitch (P.inheritAt b m t) p) x b m u p b f := by
    refine ⟨w,v.toHinge,v.mq,z.left,w.fp eq,Nat.le_of_lt z.gt,
      .inr ⟨rfl,z.gt,t,d,w.stops k n,?_⟩⟩
    intro r hr
    rw [←v.pre.eq (Nat.le_of_eq d.target.size.symm),d.target.high hr]
  exact c.state old
end FreeSkip

end BM.Table
