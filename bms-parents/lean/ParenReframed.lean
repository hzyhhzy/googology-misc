import ParenChartPump
import ParenOnward
/-!
Simultaneously change the background of the long return,
short return, and generator. The descent remains as original
data while rows and internal periods can be read in the image.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Reframed (X Y G U V B : Table h) (a d k : Nat) (f : Nat → Nat) : Prop
    extends Clamp X Y G a d where
  x : Chart X U a k f
  y : Chart Y V a k f
  g : Chart G B a k f
  uv : U.take (a+k)=V.take (a+k)
  vb : V.take (a+k)=B.take (a+k)
  mu : U.Marked
  mv : V.Marked
  mb : B.Marked

theorem Clamp.endY (w : Clamp X Y G a d) : Y.Live :=
  Nat.lt_trans (Nat.succ_pos _) w.active
theorem Clamp.endX (w : Clamp X Y G a d) : X.Live := by
  unfold Live;rw [w.top];exact w.endY
theorem Clamp.prefixY (w : Clamp X Y G a d) (e : Y.n=G.root) :
    SameLow (G.take G.root) Y G.top := by
  have f := w.order e
  have len : (G.take G.root).n = G.root := Nat.min_eq_left (Nat.le_of_lt w.live.lt)
  refine ⟨⟨len.trans e.symm,?_⟩,?_⟩
  · intro i hi r
    rw [len] at hi;rw [G.take_p (Nat.le_of_lt hi),w.prior (by omega : i<Y.n)]
  intro r hr
  rw [len,G.take_p (Nat.le_refl _),w.terminal (by omega : r<Y.top),e]

theorem Clamp.offer [R : Rank h] (w : Clamp X Y G a d) (e : Y.n=G.root) :
    Offer Y G G.top G.n := by
  have l := w.right
  apply w.descend.offer (Nat.le_of_lt l)
  · have g := w.descend.lex (by intro eq;rw [eq] at l;omega)
    exact g.pre_left (G.take_pre _)
  rw [e];exact w.prefixY e

namespace Reframed
variable (w : Reframed X Y G U V B a d k f)
include w

theorem topU : U.top=X.top := w.x.top_eq w.ltx
theorem topV : V.top=Y.top := w.y.top_eq w.lty
theorem topB : B.top=G.top := w.g.top_eq w.ltg
theorem rootB : B.root=G.root+k := w.g.root w.live w.bound
theorem widthB : B.w=G.w := w.g.width w.live w.bound
theorem liveB : B.Live := by unfold Live;rw [w.topB];exact w.live
theorem lowB : a+k < B.root := by rw [w.rootB];have := w.bound;omega
theorem lenUV : U.n=V.n+d*B.w := by rw [w.x.len,w.y.len,w.widthB,w.len];omega
theorem ltVB : V.n<B.n := by rw [w.y.len,w.g.len];have := w.right;omega
theorem lowV : B.root ≤ V.n := by rw [w.y.len,w.rootB];have := w.left;omega

theorem oldV (hi : i<V.n) (r : Nat) : V.p i r=B.p i r :=
  w.y.past w.g w.vb hi (Nat.le_of_lt w.right) (fun _ h => w.prior h) _

theorem terminalV (hr : r<V.top) : V.p V.n r=B.p V.n r := by
  rw [w.topV] at hr
  rw [w.y.len]
  exact w.y.agree w.g w.vb (Nat.le_refl _) (Nat.le_of_lt w.right) (w.terminal hr)

theorem oldPump : U.take (a+k)=(B.pump d).take (a+k) := by
  rw [w.uv,w.vb]
  have l := Nat.lt_trans w.lowB w.liveB.lt
  exact take_same _ (Nat.le_of_lt l) (by rw [w.liveB.pump_n];omega)
    (fun _ hi _ => (pump_old (Nat.lt_of_le_of_lt hi l) _ _).symm)

theorem priorU (hi : i<U.n) (r : Nat) : U.p i r=(B.pump d).p i r :=
  w.x.past (w.g.pump w.live w.bound d) w.oldPump hi
    (by rw [w.len,w.live.pump_n];have := w.right;omega) (fun _ h => w.prev h) _

theorem terminalU (hr : r<U.top) : U.p U.n r=(B.pump d).p U.n r := by
  rw [w.topU] at hr
  rw [w.x.len]
  exact w.x.agree (w.g.pump w.live w.bound d) w.oldPump (Nat.le_refl _)
    (by rw [w.len,w.live.pump_n];have := w.right;omega) (w.low hr)

end Reframed
end BM.Table
