import ParenProtectedReturn
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- A stronger condition at initialization. One highest reference
in the final component works simultaneously for every lower height. -/
structure FreshRoot (P : Table h) (i r a x l : Nat) : Prop where
  high : 1<r
  head : 0<P.p i 1
  const : ∀ ⦃s⦄, 0<s → s<r → P.p i s=P.p i 1
  upper : Capped P i r i
  base : i≤a
  body : Span P a l
  start : a<x
  last : x≤l
  used : P.p x r=i
  zone : Forbidden P i i l
  endAt : 0<P.control l → P.control l<r → P.p l (P.control l)≠i

def Seeded (P : Table h) (i : Nat) :=
  Capped P i 1 i ∨ ∃ r a x l, FreshRoot P i r a x l

theorem FreshRoot.eqEnd (w : FreshRoot P i r a x l) (u : LastSpan P i s b y)
    (hs : 1<s) : y=l ∧ s<r := by
  obtain ⟨j,k,hj,jy,sk,hit⟩ := u.hit
  have jn := Nat.le_trans jy u.right.le
  have ib := u.left.base
  have sr : s<r := Nat.lt_of_lt_of_le sk (Nat.le_of_not_gt fun h => w.upper
    (by omega) jn h hit)
  have jl : j≤l := Nat.le_of_not_gt fun g => w.zone.capped g jn (by omega) hit
  have xy : x≤y := Nat.le_of_not_gt fun h => u.capped h (Nat.le_trans w.last w.body.le) sr w.used
  exact ⟨Nat.le_antisymm (u.span.force w.zone.right ib (by omega))
    (w.body.force u.right w.base (by have := w.start;omega)),sr⟩

theorem FreshRoot.watch (w : FreshRoot P i r a x l) : Watch P i i := by
  refine ⟨?_,fun _ => ⟨_,w.zone⟩,?_⟩
  · intro j m ij jn hm e
    have mr := Nat.le_of_not_gt fun h => w.upper ij jn h e
    exact ⟨w.head,fun _ h b => w.const h (by omega)⟩
  intro s b y hs _ u lo e pos
  obtain ⟨rfl,q⟩ := w.eqEnd u hs
  exact False.elim (w.endAt pos (by omega) e)

theorem Seeded.watch (w : Seeded P i) : Watch P i i := by
  rcases w with e|⟨_,_,_,_,f⟩
  · exact .free e
  exact f.watch

theorem Fence.carrySpan (w : Fence P Q a t l) (v : Span P d x) (e : a≤d) :
    Span Q (d+1) (x+1) := by
  have n := v.le
  refine ⟨by have := v.lt;omega,by rw [w.len];omega,?_⟩
  intro i hi ix
  obtain ⟨y,b,c,g,h⟩ := v.cross (by omega : d<i-1) (by omega)
  exact ⟨y+1,by omega,by omega,by rw [w.more (by omega) (by omega) (by omega) (by omega)];omega,
    by rw [w.more (by omega) (by omega) (by omega) (by omega)];omega⟩

end BM.Table
