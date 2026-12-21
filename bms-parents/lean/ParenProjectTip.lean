import ParenProjectPart
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Focus.highAt (w : Focus P x) (hr : 0<r) (v : Nearby P x r) (l : P.p x r<y)
    (yx : y<x) (c : Chain P (r-1) x y) : P.p x r≤P.p y r := by
  have t := w.interval (P.lt w.pos _) hr v (c.next (Nat.ne_of_gt yx)) (Nat.le_of_lt l)
  exact (t.next (Nat.ne_of_gt l)).le

theorem Landing.tests (w : Landing P x b m u t) (bi : b<i) : HighTest P i 0 x := by
  intro y r iy yx hr _ l c
  rcases Nat.lt_trichotomy r m with e|e|e
  · exact w.highAt (by omega) (w.early _ (by omega) e) l yx c
  · subst r;rw [w.edge];exact w.latest _ (by omega) yx c
  have h := w.topX
  rw [control_take P w.le] at h
  rw [P.above_control (by omega : P.control x<r)]
  exact Nat.zero_le _

theorem Journey.tip (w : Journey P x Y Z C G d f) :
    HighTest (Z.quotient G d) G.root 0 (Z.quotient G d).n := by
  by_cases e : Z=Y.selectColumn C G d
  · rw [e]
    exact (w.stage.chooseStage.proper.calm (Nat.le_refl _) 0).test.relax (Nat.zero_le _) (Nat.zero_le _)
  apply w.localQ.test w.toGateSource
  rw [w.choice,selectMarked] at e
  split at e
  · rename_i h
    have v := w.input
    cases v with
    | plain _ _ => exact False.elim (h.1 rfl)
    | lower _ _ z _ _ =>
      have l := h.2.1
      rw [z.missed] at l
      exact z.tests l
  exact False.elim (e rfl)

theorem Casting.block (w : Casting P x Y Z C G d p f) :
    LocalBlock (P.stitch (Z.quotient G d) p) G.root (Z.quotient G d).n := by
  apply w.part.block w.stage.live.pos (Nat.le_refl _) (fun _ u l => False.elim (by omega)) w.tip
  intro lt
  have e := w.part.width
  apply w.view.screen w.part.place
  exact w.pilot.fit (by rw [w.nc];omega)

theorem LocalBlock.test (w : LocalBlock P i x) : HighTest P i 0 x :=
  fun _ _ a b c _ l h => w.high a b (Nat.le_refl _) c l h

theorem Projection.oldScreen (w : Projection Z U C G d) (pre : Pre U Q)
    (hi : i≤G.root) (e : Fits Z C i)
    (t : TwinView Z C U (C.quotient G d) G.root (d*G.w) G.top) :
    Screen Q i U.n := w.screen pre (t.fitAt (Nat.mul_pos w.pos w.live.wpos) hi e)

end BM.Table
