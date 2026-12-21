import ParenDirect
/-!
Instantiate a direct return before any surrounding copies.
Two continuation relations can be aligned even when one of
them leaves a longer original interval in place.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat} {U V : Table h}

theorem Hinge.over (d : Hinge P U a s p q) (e : Hinge P V a s (p+t) v) :
    Hinge U V a s (q+t) v := by
  have sa := d.size
  have sb := e.size
  have hq := d.right
  have he := e.le
  refine ⟨by omega,e.right,by omega,e.ge,by omega,fun h => (d.fixed h).symm.trans (e.fixed h),?_⟩
  intro u hu hv r hr
  have w := d.tail (by omega : 0 < t+u) (by omega) _ hr
  rw [←Nat.add_assoc,←Nat.add_assoc] at w
  rcases e.tail hu hv _ hr with ⟨eq,safe⟩|⟨i,hi,eq,eq'⟩
  · have l := w.same (Nat.le_trans safe.le d.left)
    exact .inl ⟨l.1.symm.trans eq,l.1 ▸ safe⟩
  rw [eq] at w
  rw [eq']
  exact .inr ⟨i,hi,(w.above d.left (by omega)).trans (by omega),rfl⟩

theorem Hinge.collapse [R : Rank h] (e : Hinge X Y a s p a)
    (mx : X.Marked) (my : Y.Marked) (mp : P.Marked) (pos : P.Live)
    (n : P.n=a) (top : P.top=s) (pre : Pre P Y) (lt : a < p)
    (small : X.take a = P.lower)
    (low : ∀ i, 0 < i → i < s → X.p p i = a)
    (high : ∀ i, s ≤ i → X.p p i = P.p a i)
    (hk : 0 < k) (desc : Desc (P.expand k) (X.take (p-1))) : X ≼ʳ Y := by
  have np : (X.take p).n=p := Nat.min_eq_left e.le
  have drop : (X.take p).drop = X.take (p-1) := by
    rw [Table.drop,np,take_take,Nat.min_eq_right (Nat.sub_le _ _)]
  have init : (X.take p).take P.n = P.lower := by
    rw [n,take_take,Nat.min_eq_right (Nat.le_of_lt lt),small]
  have pre' := pre.take_eq
  rw [n] at pre'
  apply e.drive mx my
  · rw [pre']
    refine ⟨mx.take _,mp,pos,by omega,?_,?_,?_,P,(X.take p).drop,k,id,mp,hk,rfl,?_,?_,
      .id _ _,.id _ (by rw [drop_n];omega),?_⟩
    · rw [init];exact pos.low_common (by have : 0 < P.top := pos;omega)
    · intro i hi hi';rw [np,n,X.take_p (Nat.le_refl _),low _ hi (by omega)]
    · intro i hi;rw [np,n,X.take_p (Nat.le_refl _),high _ (by omega)]
    · rw [drop];exact desc
    · rw [take_drop (by omega : P.n < (X.take p).n)];exact init
    rw [init];exact .id _ _
  rw [pre'];exact top

theorem Skip.row_same (w : Skip P x b r u) (eq : P.p x 1 = b)
    (hs : 0 < s) (lt : s < r) : P.p x s = b :=
  Nat.le_antisymm (Nat.le_trans (w.mp.row_le w.le hs) (Nat.le_of_eq eq))
    (((w.under lt).next (Nat.ne_of_gt w.bx)).le)

theorem Skip.oneStep (_w : Skip P x b r u) (z : Segment P b x p x)
    (eq : P.p x 1 = b) : p+1=x := by
  have := z.gt
  have := z.left.base
  by_cases e : p+1 < x
  · have := z.twig.last e;omega
  omega

theorem Skip.upperRow (w : Skip P x b r u) (ht : (P.take x).top = r)
    (hs : r ≤ s) : P.p x s = (P.capAt b r u).p b s := by
  rcases Nat.eq_or_lt_of_le hs with e|g
  · rw [←e,w.edge,w.crown.hit]
  have y := top_zero (by omega : (P.take x).top < s)
  rw [w.len,P.take_p (Nat.le_refl _)] at y
  rw [y,w.crown.above g]

theorem Skip.shorter [R : Rank h] (w : Skip P x b r u)
    (e : Aimed P Q b r u x) : Q ≼ʳ P := by
  have c := e.flip.keep 0
  have t : Hinge (Q.take b) (P.take x) b r b (P.take x).n := by rw [w.len];exact c
  apply e.flip.image e.mq w.mp (f := move b ((P.take x).n-b))
  apply t.point e.up.pos
  · intro i hi
    rw [w.len];exact (w.under hi).cut (P.take_pre _) (Nat.le_of_eq w.len.symm)
  intro i _ hi
  rw [Q.take_p (Nat.le_refl _)]
  rcases Nat.eq_or_lt_of_le hi with g|l
  · rw [←g,e.toU,w.len,←w.edge,←P.take_p (Nat.le_refl x)]
    exact .one _ _ _
  rw [e.clear _ l];exact .zero _ _ _

end BM.Table
