import ParenInitialStore
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-- A map of the active suffix. The final controller is deliberately
excluded. It is handled either by the next seam or by projection. -/
structure Trail (X P : Table h) (u i p d j s : Nat) (g : Nat → Nat) : Prop where
  wide : p<X.n
  old : ∀ x, x<u → g x=x
  anchor : g u=i
  start : ∀ ⦃x⦄, p<x → x≤X.n → d≤g x
  last : g X.n=j
  mono : ∀ ⦃x y⦄, p<x → x<y → y≤X.n → g x<g y
  path : ∀ ⦃x r⦄, p<x → x≤X.n → 0<r → (x=X.n → r<s) →
    Chain P r (g x) (g (X.p x r))

theorem Trail.stop (w : Trail X P u i p d j s g) (px : p<x) (xn : x≤X.n) :
    g x≤j := by
  rw [←w.last]
  rcases Nat.eq_or_lt_of_le xn with rfl|l
  · exact Nat.le_refl _
  exact Nat.le_of_lt (w.mono px l (Nat.le_refl _))

theorem Kin.trail (e : Kin X Y i u m p q) (v : Trail X P i i p d j s g) :
    ∃ f, Trail Y P u i q d j s f := by
  let F := combo p q (fun x => if x=u then i else x) g
  have l := e.len
  have c := v.wide
  have a := e.ui
  have b := e.uq
  have n : ∀ ⦃x⦄, q<x → F x=g (p+(x-q)) := by
    intro x h;unfold F combo;rw [if_neg (by omega)]
  refine ⟨F,by omega,?_,?_,?_,?_,?_,?_⟩
  · intro x hx;unfold F;rw [combo_old (by omega : x≤q),if_neg (by omega)]
  · unfold F;rw [combo_old b,if_pos rfl]
  · intro x hx h;rw [n hx];exact v.start (by omega) (by omega)
  · rw [n (by omega : q<Y.n),show p+(Y.n-q)=X.n by omega,v.last]
  · intro x y hx h h';rw [n hx,n (by omega : q<y)];exact v.mono (by omega) (by omega) (by omega)
  intro x r hx h hr lo
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hx)
  have hz : 0<z := by omega
  have y := v.path (by omega : p<p+z) (by omega) hr (by omega)
  unfold F
  rw [combo_new hz]
  rcases e.pair hz h hr with ⟨eq,lt⟩|⟨eq,eq',_⟩|⟨k,hk,eq,eq'⟩
  · rw [eq,v.old (Y.p (q+z) r) (by omega)] at y
    rw [combo_old (by omega : Y.p (q+z) r≤q),if_neg (by omega)];exact y
  · rw [eq,v.anchor] at y
    rw [eq',combo_old b,if_pos rfl];exact y
  rw [eq] at y;rw [eq',combo_new hk];exact y

theorem Leg.pull (w : Leg P m t u i j d)
    (dx : d≤x) (xj : x≤j) (hr : 0<r) (lo : x=j → r<m)
    (ok : a≤i ∨ d≤a)
    (c : Chain (P.mounted m u i d j) r (x+P.offset u i d) (squash i d (P.offset u i d) a)) :
    Chain P r x a := by
  apply w.graft.back' (by unfold Graft.Watch;omega) dx xj (by have := w.height;omega)
  apply c.same
  intro y _ hy
  unfold mounted
  rcases Nat.eq_or_lt_of_le (by omega : y≤j+P.offset u i d) with eq|lt
  · subst y;exact (w.crown.beforeRow (by omega : r<m)).symm
  exact (w.crown.prior lt _).symm

end BM.Table
