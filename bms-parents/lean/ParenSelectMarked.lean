import ParenOuterPilot
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Landing.missed (z : Landing P x b m u t) : P.missed x (P.control x)=b := by
  have e := z.topX
  rw [control_take P z.le] at e
  rw [e]
  have v : Bypass P x m b := by
    unfold Bypass;rw [z.edge];exact ⟨z.path,z.ub,z.low⟩
  have bx := z.bx
  have bp := Nat.lt_trans z.ux z.ub
  have l : b≤P.missed x m := lastHit.maximal bp (by omega) (decide_eq_true v)
  have q : Bypass P x m (P.missed x m) := of_decide_eq_true (lastHit.hit (Nat.lt_of_lt_of_le bp l))
  have z' := q.2.2
  rw [z.edge] at z'
  exact Nat.le_antisymm (Nat.le_of_not_gt fun g => Nat.not_le_of_lt z'
    (z.latest _ g (Nat.lt_of_le_of_lt q.1.le (P.lt z.pos _)) (.step q.1))) l

theorem Skip.notLower (z : Skip P x b m u) : P.take x≠P.inheritAt x m b := by
  intro e
  have s := z.edge
  rw [←P.take_p (Nat.le_refl x) m,e,z.lowerCrown.high (Nat.le_refl _)] at s
  exact Nat.ne_of_lt z.low s

/-- No private endpoints are needed in this test. When the skipped
column is earlier than the anchor, we can retain a fitting suffix. -/
def selectMarked (P : Table h) (x : Nat) (Y C G : Table h) (d : Nat) :=
  if P.take x≠Y ∧ P.missed x (P.control x)<G.root ∧ Fits (P.take x) C G.root
  then P.take x else Y.selectColumn C G d

structure Journey (P : Table h) (x : Nat) (Y Z C G : Table h) (d : Nat) (f : Nat → Nat)
    : Prop extends Flight P x Y Z C G d where
  input : GateInput P x f Y
  choice : Z=P.selectMarked x Y C G d

theorem GateInput.journey (v : GateInput P x f Y) (w : GateSource P x Y C G d) :
    Journey P x Y (P.selectMarked x Y C G d) C G d f := by
  refine ⟨?_,v,rfl⟩
  unfold selectMarked
  split
  · rename_i q
    apply w.absolute q.2.2
    cases v with
    | plain _ _ => exact False.elim (q.1 rfl)
    | @lower b m u t z _ land _ _ =>
      have lt := q.2.1
      rw [land.missed] at lt
      intro e r hr
      apply Eq.symm (z.lowerCrown.under _)
      apply Nat.lt_of_not_ge
      intro le
      have := (z.seamSource w e (Nat.le_trans le hr)).1
      omega
  exact w.normal

theorem Journey.actual (w : Journey P x Y Z C G d f) (fx : x≤f G.root)
    (bd : Boundary (P.take x) G.root) :
    Z=P.take x := by
  have fit := w.input.fit w.toGateSource w.stage.live.pos (Nat.le_refl _) fx bd
  rw [w.choice,selectMarked]
  have v := w.input
  cases v with
  | plain _ _ =>
    rw [if_neg (fun q => q.1 rfl),selectColumn]
    split
    · rfl
    exact (external_correct w.stage.steps _).now fit
  | @lower b m u t z _ land _ _ =>
    have ba : b<G.root := Nat.lt_of_not_ge fun g => Nat.not_le_of_lt (z.exposed w.stage.live.pos g) fx
    rw [land.missed,if_pos ⟨z.notLower,ba,fit⟩]

end BM.Table
