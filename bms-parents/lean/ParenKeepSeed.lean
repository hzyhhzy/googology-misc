import ParenFencePast
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Fence
variable (w : Fence P Q a t l)
include w

theorem keepRoot (ai : a<i) (v : FreshRoot P i r d x z) :
    FreshRoot Q (i+1) r (d+1) (x+1) (z+1) := by
  have id0 := v.base
  have dx := v.start
  have xz := v.last
  have zn := v.body.le
  have high := v.high
  have near : i≠l := by
    intro e
    have k := w.toWall.limit w.mp (by omega : l<x) (by omega) (by omega : 0<r) (by rw [v.used];omega)
    rw [v.used] at k;omega
  refine ⟨v.high,?_,?_,w.keepCap ai (Nat.le_refl _) v.upper,by omega,w.carrySpan v.body (by omega),
    by omega,by omega,(w.after (by omega) (by omega) (by omega) ai).mpr v.used,w.keepZone ai v.zone,?_⟩
  · rw [w.shift ai (by omega) _ (by omega)]
    exact Nat.lt_of_lt_of_le v.head (move_low _ _ _)
  · intro s hs sr
    rcases Nat.lt_or_gt_of_ne near with h|h
    · rw [w.inner ai h hs,w.inner ai h (by omega : 0<1),v.const hs sr]
    rw [w.outer h (by omega) hs,w.outer h (by omega) (by omega : 0<1),v.const hs sr]
  rw [w.control (by omega : a<z) zn]
  intro pos hr h
  exact v.endAt pos hr ((w.after (by omega) zn pos ai).mp h)

theorem keepSeed (ai : a<i) (v : Seeded P i) : Seeded Q (i+1) := by
  rcases v with b|⟨_,_,_,_,e⟩
  · exact .inl (w.keepCap ai (Nat.le_refl _) b)
  exact .inr ⟨_,_,_,_,w.keepRoot ai e⟩

theorem earlierHeight (p : 0<i) (ia : i<a) : Q.incoming i=P.incoming i := by
  apply Nat.le_antisymm
  · by_cases y : 0<Q.incoming i
    · obtain ⟨j,b,n,e⟩ := incoming_of_edge p y
      rcases Nat.lt_trichotomy j (a+1) with f|f|f
      · rw [w.old (by omega : j≤a)] at e;exact incoming_hi p y e
      · subst j;rw [w.tip _ y] at e;split at e
        · omega
        exact incoming_hi p y e
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (by omega : 1≤j)
      rw [Nat.add_comm] at hx;subst j
      rw [w.len] at n
      rw [w.shift (by omega) (by omega) _ y] at e
      have : P.p x (Q.incoming i)=i := by
        have := w.lim_lo (i:=x) (r:=Q.incoming i)
        unfold move at e;split at e <;> omega
      exact incoming_hi p y this
    omega
  by_cases y : 0<P.incoming i
  · obtain ⟨j,_,n,e⟩ := incoming_of_edge p y
    by_cases h : j≤a
    · rw [←w.old h] at e;exact incoming_hi p y e
    exact incoming_hi p y ((w.less (by omega : a<j) n y (by omega)).trans e)
  omega
end Fence

end BM.Table
