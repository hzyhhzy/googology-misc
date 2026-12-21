import ParenOpening
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]
include R

theorem FreeSkip.dispatch (w : FreeSkip P x b m u f) :
    PlanOK P x f (P.skipPlan x b m u) := by
  have z := P.segment w.bx w.le
  unfold skipPlan
  dsimp only
  split
  · rename_i hi;exact OpenEdit.active w z hi rfl
  rename_i low
  have ht : (P.take x).top=m := by have := w.top;omega
  have cut : P.nextWall b x=x := by have := z.le;omega
  rw [cut] at z
  split
  · rename_i e;exact OpenEdit.direct w z ht e rfl
  rename_i ne
  have g : b<P.p x 1 := Nat.lt_of_le_of_ne (w.firstPath.next (Nat.ne_of_gt w.bx)).le (Ne.symm ne)
  have a := P.land_path b m u
  have land := w.lands ht g a
  split
  · rename_i same
    split
    · rename_i std
      exact OpenEdit.last w (w.returnCase ht g a same (standardB_iff.mp std) z.right)
    rename_i bad
    exact GateInput.lower w z.right land same (fun t => bad (standardB_iff.mpr t))
  rename_i n
  exact OpenEdit.higher w z land rfl n rfl

theorem Focus.openingSpec (w : Focus P x) (v : ClosedBlocks P f) :
    PlanOK P x f (P.opening x) := by
  unfold opening
  split
  · rename_i o;exact GateInput.plain w o
  rename_i no
  split
  · rename_i eq
    exact ((Skip.find w eq no).free v).dispatch
  rename_i e
  exact OpenEdit.crack (w.freeCrack e v)

theorem Marked.firstPlan (mp : P.Marked) (bad : ¬P.seed.Standard) :
    PlanOK P.seed P.seed.failure id (P.seed.opening P.seed.failure) :=
  (Focus.find mp.seed_spec.1 bad).openingSpec mp.seed_spec.2.2.2.closed

end BM.Table
