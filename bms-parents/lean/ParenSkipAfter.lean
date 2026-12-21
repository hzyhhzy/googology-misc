import ParenSkipInside
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace SkipPatch
variable (w : SkipPatch P Q x b m u p q f)
include w

theorem calmAt (ui : u<i) : Calm Q i b := by
  have g := w.toFocus.calm w.bx i
  constructor
  · intro y h e yb f
    rw [←w.one] at h e ⊢
    rw [←w.hinge.past yb] at f ⊢
    exact g.first h e yb f
  intro y r hr h e yb z
  by_cases l : m≤r
  · have := w.rear l;omega
  rw [←w.hinge.same (Nat.le_refl b) (by omega : r<m)] at h e ⊢
  rw [←w.hinge.past yb]
  exact g.high hr h e yb (z.same (fun _ _ k => w.hinge.same k (by omega)))

theorem stable (v : ExtraPart P Q x b m u q) (ui : u<i) :
    StableRoot P Q (b-1) b p q i := by
  have eq := Nat.sub_add_cancel w.bn
  have l := w.hinge.right
  constructor
  · rw [eq];exact fun _ _ => ⟨w.hinge.left,w.one⟩
  · rw [eq];intro y h n e
    exact Nat.le_of_not_gt fun g => Nat.not_le_of_lt
      (w.silent v ui h n (by omega : 0<1) (Nat.le_of_lt g)) e
  rw [eq]
  intro _ y r _ _ _ _ h
  have d : r<m := Nat.lt_of_not_ge fun g => by have := w.rear g;omega
  refine ⟨w.hinge.same (Nat.le_refl _) d,?_⟩
  rcases Nat.eq_or_lt_of_le d with e|e
  · rw [show r+1=m from e];exact w.rise.1
  exact Nat.le_of_eq (w.hinge.same (Nat.le_refl _) e)

theorem after (v : ExtraPart P Q x b m u q) (z : Bed P i t) (tb : t<b) :
    EndAfter P Q (b-1) b p q i t := by
  intro s d a k e _ l
  have := z.base;have := w.px;have := w.hinge.left
  have h := e.meets l
  have x0 := w.pastWall (by omega) (by omega) e.old.right
  have ui := w.underCalm (e.old.calm z.watch e.td (by omega) x0)
  refine ⟨w.stable v ui,?_⟩
  intro y _ g k
  by_cases eq : y=b
  · rw [eq];exact w.calmAt ui
  exact v.calm ui (by omega) (by omega) k

theorem beforeBed (v : ExtraPart P Q x b m u q) (z : Bed P i t) (tb : t<b) : Bed Q i t :=
  (w.history v z tb).upstream (w.prov v) (w.toFocus.prior (by have := w.bx;omega)) z
    (w.zone v z tb) (w.inside v z tb) (w.after v z tb)

end SkipPatch

end BM.Table
