import ParenLaunchTip
/-!
Read the interval from the first child up to the following
station. The earlier part can have a different embedding
from the part after the cut.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Walk (P Y H : Table h) (d j m k a : Nat) (f g : Nat → Nat) : Prop where
  ad : a<d+k
  endAt : j+k≤Y.n
  pre : Emb (Y.take (d+k-1)) H g
  old : ∀ x, x<a → g x=x
  row : ∀ ⦃x r⦄, d≤x → x≤j → 0<r → (x=j → r<m) →
    if P.p x r<d then
      Y.p (x+k) r<d+k ∧ g (Y.p (x+k) r)=f (P.p x r)
    else Y.p (x+k) r=P.p x r+k

namespace Walk
theorem clone (v : Walk P Y Q d j m k a f g) (w : Crossing P m t u i j d)
    (spr : Sprig P X i d j l m) (e : Emb (X.take (d+l-1)) A f)
    (dx : d≤x) (xj : x≤j) (hr : 0<r) (lo : x=j → r<m) :
    let F := retarget (d+k-1) A.n g
    (A.join X (d+l-1) f).p (F (x+k)) r=F (Y.p (x+k) r) := by
  have id := w.arm.gt
  have xn := spr.n
  have eq : x+k-(d+k-1)=x+l-(d+l-1) := by omega
  dsimp only
  rw [retarget_new (by omega : d+k-1<x+k),eq,e.join_eq (by omega)
    (by omega : d+l-1<x+l) (by omega) hr,spr.copy dx xj hr lo]
  have y := v.row dx xj hr lo
  by_cases b : P.p x r<d
  · rw [if_pos b] at y ⊢
    have s := w.safe dx (Nat.le_trans xj w.jn) hr
    unfold Clean at s
    rw [Nat.min_eq_right (by omega : P.p x r≤i),retarget_old (by omega : P.p x r≤d+l-1),
      retarget_old (by have := y.1;omega : Y.p (x+k) r≤d+k-1),y.2]
  rw [if_neg b] at y ⊢
  rw [y,retarget_new (by omega : d+l-1<P.p x r+l),
    retarget_new (by omega : d+k-1<P.p x r+k)];omega

theorem runway (v : Walk P Y Q d j m k a f g) (w : Crossing P m t u i j d)
    (spr : Sprig P X i d j l m) (e : Emb (X.take (d+l-1)) A f)
    (pre : Pre Q A) :
    Runway Y (A.join X (d+l-1) f) a (j+k) m (retarget (d+k-1) A.n g) := by
  have id := w.arm.gt
  have dj := w.dj
  have ad := v.ad
  have n := v.endAt
  have xn := spr.n
  let F := retarget (d+k-1) A.n g
  have m0 := v.pre.extend pre
  have mn : ∀ ⦃x y⦄, x<y → F x<F y := fun _ _ h => m0.retarget_mono (by omega) h
  let R := A.join X (d+l-1) f
  have len : F (j+k)=R.n := by
    unfold R F;rw [retarget_new (by omega : d+k-1<j+k),join_n,xn];omega
  have size : (Y.take (j+k-1)).n=j+k-1 := Nat.min_eq_left (by omega)
  have e0 : Emb (Y.take (j+k-1)) R F := by
    refine ⟨by unfold F;rw [retarget_old (Nat.zero_le _),m0.zero],
      by rw [size,←len];exact Nat.le_of_lt (mn (by omega)),fun h _ => mn h,?_⟩
    intro x hx r hr
    rw [size] at hx;rw [Y.take_p hx]
    by_cases h : x<d+k
    · have e1 := (m0.extend (A.join_pre X (d+l-1) f)).hit
        (by rw [take_n];omega : x≤(Y.take (d+k-1)).n) r
      rw [Y.take_p (by omega : x≤d+k-1)] at e1
      unfold F
      rw [retarget_old (by omega : x≤d+k-1),
        retarget_old (by have := Y.le x r;omega : Y.p x r≤d+k-1)]
      exact e1
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k≤x)
    rw [Nat.add_comm k b]
    apply Chain.step
    rw [v.clone w spr e (by omega : d≤b) (by omega) hr (by omega)]
    exact .refl _
  refine ⟨by omega,n,e0.cut (R.take_pre (R.n-1)) ?_,?_,?_⟩
  · change F (Y.take (j+k-1)).n≤R.drop.n
    rw [size,drop_n,←len];have := mn (by omega : j+k-1<j+k);omega
  · intro x hx;rw [retarget_old (by omega : x≤d+k-1),v.old _ hx]
  intro r hr lo
  change R.p R.n r=F (Y.p (j+k) r)
  rw [←len]
  exact v.clone w spr e dj (Nat.le_refl _) hr (fun _ => lo)
end Walk
end BM.Table
