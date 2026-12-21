import ParenStretchSeats
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

namespace GatePatch
variable (w : GatePatch P Q x Y Z U C G d p f)
include w

theorem copyUsed : ¬Auxiliary P (G.root+d*G.w) := by
  intro z
  rcases Nat.eq_or_lt_of_le w.endV with e|e
  · have g := z.short
    rw [e] at g
    have v := w.input
    cases v with
    | plain _ _ =>
      have := (w.toGateSource.breach (w.nc.trans e.symm)
        (fun _ _ => (P.take_p (Nat.le_refl _) _).symm)).high
      have : 0<G.top := w.stage.live
      omega
    | lower a _ d _ _ =>
      have t := d.topX
      rw [control_take P w.le] at t
      have := a.row;omega
  exact z.leaf e w.le w.toCopy

theorem strict (old : MarkedState P f c' N) (free : f G.root<x) :
    c' G.root<c' (G.root+d*G.w) :=
  old.palette.apart w.stage.live.pos w.stage.lt (Nat.le_trans w.endV w.le)
    (old.tended.soon w.stage.live.pos w.stage.lt w.le free w.toCopy) w.copyUsed

theorem later (old : MarkedState P f c' N) (free : f G.root<x) (pi : p<i) (n : i≤P.n) :
    c' G.root<c' i := by
  by_cases e : G.root+d*G.w≤i
  · exact Nat.lt_of_lt_of_le (w.strict old free)
      (old.palette.mono (by have := w.stage.lt;omega) e n)
  have := w.endV
  have z := P.segment w.anchor w.le
  rw [←w.prev (by omega)] at z
  obtain ⟨j,h,jl,l,g⟩ := z.twig.cross (by omega : p<p+1) (by have := z.le;omega)
  have used : ¬Auxiliary P (p+1) := fun a => a.unused h (Nat.le_trans jl z.right.le)
    (by omega : 0<1) (by omega)
  have := w.fp;have := w.slot.left
  exact Nat.lt_of_lt_of_le (old.palette.apart w.stage.live.pos (by omega) (by omega)
    (by omega) used) (old.palette.mono (by omega) (by omega) n)

theorem space (old : MarkedState P f c' N) (free : f G.root<x) :
    U.n+1-G.root≤capacity N (c' G.root) := by
  have := w.strict old free
  have a := w.stage.lt
  have n := Nat.le_trans w.endV w.le
  have l := old.palette.suffix (by omega) n (k := N-c' G.root-1) (by omega)
  have := w.width;have := w.le
  unfold capacity;omega

theorem prefixLayout (old : MarkedState P f c' N) (ia : i≤G.root) (z : Start f i) :
    Layout Q (i-1) f c' := by
  have := w.anchor;have := w.le
  apply Layout.unchanged old (by omega) z
  · intro j hi h _ b
    exact w.beforeBed b (by have := z hi h;omega)
  intro j hj l
  exact w.fringe.earlyAux w.prov hj (by omega)

theorem outside (old : MarkedState P f c' N) (free : f G.root<x)
    (b : LocalBlock Q G.root U.n) : InBounds Q N := by
  have a := w.stage.live.pos
  have n := Nat.le_trans (Nat.le_of_lt w.anchor) w.le
  have c := w.slot.detached.wall
  have z := w.slot.rootGuard w.mp w.mq a (Nat.le_refl _) c
    (old.tended.watch a n) w.fp (w.rootEq (Nat.le_refl _))
  have root : Bed Q G.root U.n := ⟨b,z.right,z.watch (fun _ => w.outsideRoot old.tended free)⟩
  have start := w.startAt old.tended free
  have strict ⦃j⦄ (h : 0<j) (l : j<G.root) : c' j<c' G.root :=
    old.palette.start a n start w.rootUsed h l
  have q := (w.prefixLayout old (Nat.le_refl _) start).append root (fun _ h l => strict h l)
  have e := w.slot.hinge.parallel
  apply e.joinLayout old w.mq (old.tended.clear c (fun _ => w.fp)) q
  · intro i hi _
    have := w.slot.left
    rw [setBlock];split
    · exact ⟨i,hi,by omega,rfl⟩
    exact ⟨G.root,a,w.slot.left,rfl⟩
  exact e.stretch old.palette.toSeats a w.slot.left w.an (fun _ h l => strict h l)
    (fun _ h l => w.later old free h l) (w.space old free)

end GatePatch

theorem Casting.state (w : Casting P x Y Z C G d p f) (old : MarkedState P f c' N) :
    InBounds (P.stitch (Z.quotient G d) p) N := by
  rcases Nat.lt_or_ge (f G.root) x with free|free
  · exact w.patch.outside old free w.block
  have eq : p=x := Nat.le_antisymm w.px (Nat.le_trans free w.free)
  subst p
  obtain ⟨g,h,_⟩ := w.inside old.tended free
  obtain ⟨i,l,s,t,b⟩ := old.tended.covers w.stage.live.pos
    (Nat.le_trans (Nat.le_of_lt w.anchor) w.le) g
  exact w.slot.hinge.parallel.withinBlock old w.slot.mq (Nat.lt_of_le_of_lt l w.anchor)
    (Nat.le_of_lt w.part.ux) s t b (w.innerBed b l t h) (w.patch.prefixLayout old l s)

end BM.Table
