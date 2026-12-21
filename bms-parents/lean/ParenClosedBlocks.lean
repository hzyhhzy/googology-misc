import ParenSeedPass
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- These are the two local consequences of private-block
ordinariness needed at a nonordinary focus. -/
structure ClosedBlocks (P : Table h) (f : Nat → Nat) : Prop extends Watched P f where
  first : ∀ ⦃a x⦄, 0<a → a<x → x≤f a → Nearby P x 1
  higher : ∀ ⦃a x r⦄, 0<a → a<x → x≤f a → 1<r → P.p x r<a → Chain P (r-1) x a → P.p x r≤P.p a r

theorem Sown.closed (w : Sown P 0) : ClosedBlocks P id :=
  ⟨w.watched,fun _ _ _ h e => False.elim (Nat.not_le_of_lt h e),
   fun _ _ _ _ h e => False.elim (Nat.not_le_of_lt h e)⟩

theorem Skip.free (w : Skip P x b m u) (c : ClosedBlocks P f) : FreeSkip P x b m u f := by
  refine ⟨w,c.toWatched,Nat.lt_of_not_ge ?_⟩
  intro h
  have e := c.higher (Nat.lt_trans w.ux w.ub) w.bx h w.row (by rw [w.edge];exact w.ub) w.xb
  rw [w.edge] at e;exact Nat.not_le_of_lt w.low e

structure FreeCrack (P : Table h) (x j b : Nat) (f : Nat → Nat) : Prop
    extends Crack P x j b, Watched P f where
  free : ∀ ⦃i⦄, 0<i → i<x → f i<x

theorem Focus.freeCrack (w : Focus P x) (e : P.gapStart x≠0) (v : ClosedBlocks P f) :
    FreeCrack P x (P.gapStart x-1) (P.prevWall (P.gapStart x-1) x+1) f :=
  ⟨Crack.find w e,v.toWatched,fun _ hi l => Nat.lt_of_not_ge
    (fun h => (w.gap_iff.mp e) (v.first hi l h))⟩

theorem FreeCrack.capped (w : FreeCrack P x j b f) (l : b<x) :
    Capped P b 1 (P.prevWall b x) := by
  have jb := w.firstCut.1
  have q := w.left
  have h := (w.root l).1
  have bp : 0<b := by omega
  have old := w.free bp l
  have y := prevWall_ge (w.endAt bp (Nat.le_trans (Nat.le_of_lt l) w.le)) old
  intro z r hz n hr hit
  obtain ⟨a,d,k⟩ := w.zone bp (by omega : f b<z) n hr hit
  have ax : x≤a := Nat.le_of_not_gt (fun e => Nat.not_le_of_lt hz (Nat.le_trans k (prevWall_ge d.right e)))
  exact Nat.ne_of_gt h (d.avoid l ax (by omega : 0<1) (by omega) (by omega)).1

theorem FreeCrack.change [R : Rank h] (w : FreeCrack P x j b f) :
    Advance P (P.patchGap x j b) := by
  obtain ⟨_,_,e⟩ := w.run w.capped
  exact e.correct

end BM.Table
