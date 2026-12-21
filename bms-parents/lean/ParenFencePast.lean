import ParenFreshFence
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Fence
variable (w : Fence P Q a t l)
include w

theorem keepCap (ai : a<i) (ip : i≤p) (v : Capped P i r p) : Capped Q (i+1) r (p+1) := by
  intro j s pj jn rs hit
  obtain ⟨y,e⟩ := Nat.exists_eq_add_of_le (by omega : 1≤j)
  rw [Nat.add_comm] at e;subst j;rw [w.len] at jn
  exact v (by omega : p<y) (by omega) rs ((w.after (by omega) (by omega) (by omega) ai).mp hit)

theorem keepWall (ai : a<i) (v : Wall P i p) : Wall Q (i+1) (p+1) := by
  have ip := v.base
  refine ⟨by omega,by rw [w.len];have := v.le;omega,?_⟩
  intro j pj jn h
  obtain ⟨y,e⟩ := Nat.exists_eq_add_of_le (by omega : 1≤j)
  rw [Nat.add_comm] at e;subst j;rw [w.len] at jn
  by_cases b : a<P.p y 1
  · rw [w.more (by omega) (by omega) (by omega) b] at h ⊢
    exact Nat.succ_le_succ (v.edge (by omega) (by omega) (by omega))
  rw [w.shift (by omega) (by omega) _ (by omega)]
  have := move_high (P.limit a t l y 1) 1 (P.p y 1)
  omega

theorem strictPast (ai : a<i) (ix : i<x) (xn : x≤P.n) (hr : 0<r)
    (bad : P.p x r<P.p i 1) : Q.p (x+1) r<Q.p (i+1) 1 := by
  rw [w.shift (by omega) xn _ hr,w.shift ai (by omega) _ (by omega)]
  have := w.lim_hi (i:=i) (r:=1)
  have := w.lim_lo (i:=x) (r:=r)
  unfold move
  split <;> split <;> omega

theorem laterSame (ai : a<i) (ix : i<x) (xn : x≤P.n) (hr : 0<r)
    (eq : P.p x r=P.p i 1) : Q.p (x+1) r≤Q.p (i+1) 1 := by
  rw [w.shift (by omega) xn _ hr,w.shift ai (by omega) _ (by omega),eq]
  have h : P.limit a t l i 1≤P.limit a t l x r := by
    unfold limit;split <;> split <;> omega
  unfold move;split <;> split <;> omega

theorem keepZone (ai : a<i) (v : Forbidden P i i p) : Forbidden Q (i+1) (i+1) (p+1) := by
  have ip := v.after
  have pn := v.right.le
  refine ⟨w.keepWall ai v.right,by omega,w.keepCap ai ip v.capped,?_⟩
  intro y r iy yp hr low high
  obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le (by omega : 1≤y)
  rw [Nat.add_comm] at e;subst y
  have lo : P.p i 1≤P.p x r :=
    Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge low (w.strictPast ai (by omega) (by omega) hr h))
  have hi : P.p x r<i := by
    apply Nat.lt_of_not_ge;intro h
    rw [w.more (by omega) (by omega) hr (by omega)] at high;omega
  obtain ⟨h,b⟩ := v.avoid (by omega : i<x) (by omega) hr lo hi
  refine ⟨Nat.le_antisymm (w.laterSame ai (by omega) (by omega) hr h) low,.inr ?_⟩
  rcases b with ⟨e,_⟩|⟨e,d⟩
  · omega
  exact ⟨by omega,(w.control (by omega) (by omega)).trans d⟩
end Fence

end BM.Table
