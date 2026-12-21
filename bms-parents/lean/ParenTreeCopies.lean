import ParenDeleteLayout
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace GateSource
variable (w : GateSource P x Y C G d)
include w

theorem room (l : k≤d) : G.root+k*G.w≤x :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _) w.endV

theorem copyOne (s : G.top=1) (l : k≤d) :
    P.p (G.root+k*G.w) 1=P.p G.root 1 := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · rw [e];exact w.copied s
  have f := w.room e
  rw [Nat.succ_mul] at f
  have := w.stage.live.wpos
  have lt : G.root+k*G.w<x := by omega
  rw [←w.old lt,w.stage.prev (by rw [w.ny];exact lt),w.stage.live.pump_old w.stage.live.lt l,
    w.stage.live.pump_head _ _ (Nat.le_of_eq s),w.prior w.stage.live.lt]

theorem inTree (e : k<d) (l : G.root+k*G.w<y) (h : y<G.root+(k+1)*G.w) :
    G.root+k*G.w≤P.p y 1 := by
  have hn := Nat.lt_of_lt_of_le h (w.room e)
  have g := w.stage.live.root_w
  rw [Nat.succ_mul] at h
  let i := y-k*G.w
  have f : i+k*G.w=y := by unfold i;omega
  have lo : G.root<i := by unfold i;omega
  have hi : i<G.n := by unfold i;omega
  rw [←w.old hn,w.stage.prev (by rw [w.ny];exact hn),←f,w.stage.live.pump_old hi
    (Nat.le_of_lt e),w.stage.live.pump_copy lo (Nat.le_of_lt hi)]
  have z := w.stage.live.inside w.stage.std.ordinary lo (Nat.le_of_lt hi)
  rw [move_ge z];omega

theorem treePath (e : k<d) (l : G.root+k*G.w≤y) (h : y<G.root+(k+1)*G.w) :
    Chain P 1 y (G.root+k*G.w) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rcases Nat.eq_or_lt_of_le l with t|t
    · rw [t];exact .refl _
    have g := P.lt (by omega : 0<y) 1
    exact .step (ih _ g (w.inTree e t h) (by omega))

theorem treeWall (s : G.top=1) (l : k≤d) :
    Wall (P.take x) (G.root-1) (G.root-1+k*G.w) := by
  have a := w.stage.live.pos
  have h := w.room l
  have n := w.len
  refine ⟨by omega,by omega,?_⟩
  intro y hy n' p
  rw [P.take_p (by omega : y≤x)] at p ⊢
  have g := w.stage.input.inside (by rw [w.ny];omega : y≤Y.n)
    (.one Y 1 y) (by rw [w.first (by omega : y≤x)];omega : Y.p y 1<G.root+k*G.w) (by omega)
  rw [w.first (by omega : y≤x),w.first h,w.copyOne s l] at g
  have := P.lt a 1;omega
end GateSource

end BM.Table
