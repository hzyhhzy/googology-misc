import ParenGapWall
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace RepairGap
variable (w : RepairGap P U Q x j b p l f)
include w

theorem zone (z : Bed P i t) (tj : t≤j) : AllowedZone P Q j b p (j+1) i t := by
  intro d jd v
  have ij := Nat.le_trans z.base tj
  have := w.bp
  rcases w.side ij v.right with l|l
  · have e := w.close ij jd (by omega) v.right (Nat.succ_pos 0) v.capped
    exact .inl ⟨j,Nat.le_refl _,by omega,e.1,e.2,fun _ _ a b => False.elim (by omega)⟩
  have := w.bx;have := w.jb
  refine .inr ⟨.inl (by omega),?_⟩
  intro y r jy e hr low high
  rw [show y=j+1 by omega,←w.fringe.past ij] at low
  rw [show y=j+1 by omega] at high
  have h := v.positive z.pos z.base (by omega)
  rcases Nat.eq_or_lt_of_le hr with he|he
  · rw [←he,w.hit] at low high
    obtain ⟨_,⟨_,_⟩|⟨_,_⟩⟩ := v.avoid (by omega : i<x) (by omega) (by omega) low high <;> omega
  rw [w.high he] at low
  omega

theorem inside (ij : i≤j) : EndInside Q i t j (j+1) := by
  intro s u d _ g lo hi
  have e : Wall Q i (j+1+0) := by rw [show j+1+0=d by omega];exact g.right
  have h := (w.fringe.rightWall ij).mpr e
  exact False.elim (w.noWall w.bp w.px (h.mono ij w.fringe.ap))

theorem below (watch : Watch P i t) (e : Echo P Q j b p (j+1) i t s d u v)
    (uq : u<j+1) : P.p x 1<i := by
  have ij := e.ia
  have := w.jb;have := w.bp;have := w.left;have := w.px;have := e.live
  have dx := e.meets uq
  have g := w.side ij e.old.right
  obtain ⟨y,hy,n,k,l⟩ := w.crossing
  have le : y≤p+v := Nat.le_of_not_gt fun z => by
    have := e.old.right.edge z n (by omega);omega
  have o := e.old.calm watch e.td (by omega : d<y) le
  exact Nat.lt_of_not_ge fun a => by
    have := o.first (by omega) l hy a;omega

theorem after (z : Bed P i t) : EndAfter P Q j b p (j+1) i t := by
  intro s d u v e _ uq
  have h := w.below z.watch e uq
  have hi := z.pos
  have small (r : Nat) (hr : 0<r) : Q.p (j+1) r<i := by
    rcases Nat.eq_or_lt_of_le hr with l|l
    · rw [←l,w.hit];exact h
    rw [w.high l];exact hi
  refine ⟨⟨fun _ h => False.elim (Nat.not_le_of_lt (small _ (Nat.succ_pos 0)) h),
    fun _ a b => False.elim (by omega),fun _ _ r _ _ hr _ l =>
      False.elim (Nat.not_le_of_lt (small r hr) l)⟩,?_⟩
  intro y _ a b
  rw [show y=j+1 by omega]
  exact ⟨fun _ h => False.elim (Nat.not_le_of_lt (small _ (Nat.succ_pos 0)) h),
    fun _ _ hr h => False.elim (Nat.not_le_of_lt (small _ (by omega)) h)⟩

theorem bed (z : Bed P i t) (tj : t≤j) : Bed Q i t :=
  (w.history z tj).upstream w.prov (w.toFocus.prior (by have := w.edge;omega)) z
    (w.zone z tj) (w.inside (Nat.le_trans z.base tj)) (w.after z)

end RepairGap

end BM.Table
