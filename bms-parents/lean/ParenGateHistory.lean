import ParenTipTrace
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Provenance.build (mp : P.Marked)
    (old : ∀ ⦃y r⦄, a<y → y≤q → 0<r → 0<Q.p y r → Q.p y r≤a → Origin P a (Q.p y r) r) :
    Provenance P Q a q := by
  constructor
  · intro y h n l g
    obtain ⟨z,s,d,e,t⟩ := old h n (by omega : 0<1) l g
    rw [←t]
    have zn : z≤P.n := by obtain ⟨_,_,m,c⟩ := d;exact Nat.le_trans c.le m
    exact d.path (mp.first zn e)
  intro y r h n l p u
  exact old h n (by omega) p u

namespace GatePatch
variable (w : GatePatch P Q x Y Z U C G d p f)
include w

theorem priorOrTip (n : y≤U.n) :
    P.p y r=Q.p y r ∨ (y=U.n ∧ (U.n=G.root → G.top≤r)) := by
  by_cases g : y<U.n
  · exact .inl (w.kept g _)
  by_cases e : y=G.root ∧ r≤G.top
  · exact .inl (w.slot.fixed (.of_le (by omega) e.2))
  exact .inr ⟨by omega,by omega⟩

theorem prov : Provenance P Q (G.root-1) U.n := by
  have ax := w.anchor;have a := w.stage.live.pos;have n := w.le;have ux := w.ux
  apply Provenance.build w.mp
  intro y r ay yn hr lo hi
  have e : Seen P (G.root-1) x := .of_gt (by omega) w.le
  rcases w.priorOrTip (r := r) yn with f|⟨rfl,h⟩
  · exact .atSite (.of_gt ay (by omega)) f
  rcases w.tip hr lo (by omega) h with ⟨b,_⟩|⟨j,_,g,_,s⟩
  · exact .atSite e b.symm
  exact .atSite (e.path g) (s (Nat.le_refl _))

theorem history (z : Bed P i t) (t0 : t<G.root) :
    History P Q (G.root-1) G.root p U.n i t :=
  w.fringe.simple (Nat.sub_add_cancel w.stage.live.pos).symm w.prov z.pos z.wall (by omega)

theorem fromCopy (a : G.root<y) (n : y<U.n) (l : Q.p y r<G.root) :
    P.p (y+d*G.w) r=Q.p y r := by
  have g := w.width
  have e := w.stage.live.slide_pump w.stage.std.ordinary.marked d
  have z := w.projected.prev (by rw [w.projected.n,w.nc];omega : y+d*G.w<Z.n) r
  rw [w.fallZ.old (by rw [w.len];omega : y+d*G.w<(P.take x).n),
    P.take_p (by omega : y+d*G.w≤x),e.copy a
      (Nat.le_trans (Nat.le_of_lt n) w.projected.extent.2.1)] at z
  rw [z,←w.projected.leading n,move_lt (by rw [w.place.eq (Nat.le_of_lt n)];exact l),
    w.place.eq (Nat.le_of_lt n)]

end GatePatch

end BM.Table
