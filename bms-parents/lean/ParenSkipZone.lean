import ParenSkipDanger
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace SkipPatch
variable (w : SkipPatch P Q x b m u p q f)
include w

theorem boundary (v : ExtraPart P Q x b m u q) (ui : u<i) (ib : i<b)
    (wall : Wall P i p) (c : Capped P i s p) : Wall Q i b ∧ Capped Q i s b := by
  have wb := w.hinge.right
  have f := w.hinge.wallAt (by omega) wall
  have h := w.fringe.later (by omega : i≤b-1) p (Nat.le_refl _) c
  constructor
  · refine ⟨by omega,by have := w.hinge.ge;omega,?_⟩
    intro y by0 n e
    rcases Nat.lt_or_ge q y with l|l
    · exact f.edge l n (by omega)
    exact Nat.le_of_lt (w.silent v ui by0 l (by omega) e)
  intro y r by0 n hr e
  rcases Nat.lt_or_ge q y with l|l
  · exact h l n hr e
  have := w.silent v ui by0 l (by omega : 0<r) (by omega);omega

theorem zone (v : ExtraPart P Q x b m u q) (g : Bed P i t) (tb : t<b) :
    AllowedZone P Q (b-1) b p q i t := by
  intro d bd h
  have a := g.base;have k := w.hinge.right;have h0 := w.bn
  have xd := w.pastWall (by omega) (by omega) h.right
  by_cases e : p=d ∧ u<i
  · obtain ⟨rfl,ui⟩ := e
    have b0 := w.boundary v ui (by omega) h.right h.capped
    refine .inl ⟨b,by omega,k,b0.1,b0.2,?_⟩
    intro y r by0 yb hr lo hi
    have z := w.risk v g tb h xd (by omega) (by omega) hr lo hi
    exact ⟨z.2.2.2.1,by omega,by rw [show y=b by omega];exact z.2.2.2.2 (by omega)⟩
  refine .inr ⟨.inl (by omega),?_⟩
  intro y r by0 yq hr lo hi
  have z := w.risk v g tb h xd (by omega) yq hr lo hi
  exact False.elim (e ⟨z.1.trans z.2.1,z.2.2.1⟩)

theorem leaf (v : ExtraPart P Q x b m u q) : Bed Q b b := by
  have n := Nat.le_trans w.hinge.right w.hinge.ge
  have k := w.ub
  refine Bed.single w.bn n ?_
  have g := w.hinge.guardRoot (v := b) w.mp w.mq (Nat.le_refl _) w.cut
    (w.watch w.bn w.crown.le) w.fp w.hinge.right w.one ?_ ?_
  · apply g.watch
    intro l h z y r by0 yb
    intro hr lo hi
    have px : p=x := by
      rcases w.choice with ⟨_,_,⟨e,_⟩|⟨eq,_⟩⟩|⟨eq,_⟩
      · exact e
      · omega
      omega
    have := w.fp;have := w.free;have := w.row
    have le : Q.p y r≤u := by
      rcases v.ext by0 yb hr (Nat.le_of_lt hi) with a|a <;> omega
    exact False.elim (z.noMiddle (w.endAt w.bn w.crown.le).base w.free (by omega)
      (by omega : 0<m) (by rw [w.edge,w.one];omega) (by rw [w.edge];omega))
  · intro y r by0 _ hr e
    exact Nat.lt_of_not_ge fun l => by
      rcases v.ext by0 l (by omega : 0<r) (by omega) with a|a <;> omega
  intro y r j hy yn hr e _ j0
  have := (w.hinge.flip.detached.safe hy yn (by omega : 0<r)
    (by have := w.hinge.right;omega)).limit (by omega) e
  exact w.hinge.same (Nat.le_refl _) (by omega)

end SkipPatch

end BM.Table
