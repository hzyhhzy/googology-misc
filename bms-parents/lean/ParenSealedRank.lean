import ParenNestedCopy
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Hinge.readPair (e : Hinge U V i m p q)
    (a : Pre A U) (b : Pre B V)
    (x : Positioned A X u r k f) (y : Positioned B Y u r k f)
    (eq : X.take (u+k)=Y.take (u+k)) (ia : i≤A.n) (ib : i≤B.n) :
    Hinge X Y (i+k) m X.n Y.n := by
  refine .empty (by rw [x.len];omega) (by rw [y.len];omega) ?_
  intro j s h
  by_cases l : j≤u+k
  · exact common_initial eq l _
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k≤j)
  have zi : z≤i := by have := h.le;omega
  rw [Nat.add_comm k z]
  apply x.toChart.agree y.toChart eq (by omega) (by omega)
  rw [a.eq (by omega : z≤A.n),b.eq (by omega : z≤B.n)]
  apply e.fixed
  unfold Safe at *;omega

variable [R : Rank h]

theorem Piece.sealedUpper (p : Piece P m t u i P.n d y z s) (w : Context P X m t u i)
    (tu : t<u) (no : ¬UsesAfter X u i P.n) (hi : ¬Capped X u m P.n)
    (v : Replacement P A m u i) (slot : Slot (P.actualTree m t u d z s) A u m (P.n-1) i) :
    X ≼ʳ X.stitch A P.n := by
  obtain ⟨r,mr,rh,used,cap⟩ := highestUse hi w.up
  have ui := w.ui
  have d := (w.det.wall.noUse (Nat.le_of_lt ui) no).detached w.mx cap
  have e := w.change v
  have sl := e.limitTo ui d
  have pr := X.stitch_pre A P.n
  have cp : CopyAt A u r := ⟨v.my,p.up,sl.right,by have := p.high;omega,rh⟩
  obtain ⟨Y,y,b,my,rk⟩ := (used.through sl cp.row).double sl.flip.detached (w.marked v) pr cp
  have c := sl.trans b
  rw [←w.endCap.n] at c
  apply Weak.trans _ rk
  have same : (P.capAt P.n m u).take u=(A.nestedCopy u r).take u := by
    rw [←cp.nested.small sl.right,w.endCap.takeOld p.length,
      ←v.before.small (by rw [w.live.n];omega : u≤(P.capAt i m u).n),w.live.takeOld ui]
  apply c.fixedRank w.mx my w.front y same
  intro U V k f l z bg mu mv
  have pos := z.restrict cp.nested sl.right
  have eq : U.take (u+k)=(V.take (A.n+k)).take (u+k) := by
    rw [take_take,Nat.min_eq_right (by have := sl.right;omega : u+k≤A.n+k),bg]
  have il : i≤(P.capAt P.n m u).n := by rw [w.endCap.n];exact Nat.le_of_lt p.lt
  have j := e.readPair w.front pr l pos eq il e.right
  obtain ⟨a,n,db⟩ := cp.readDouble z (Nat.lt_trans p.high mr)
  exact p.doubleBound ui tu v slot j mu mv (l.toChart.position ui il m)
    (pos.toChart.position ui e.right m) db mr

theorem Piece.sealedRank (p : Piece P m t u i P.n d y z s) (w : Context P X m t u i)
    (tu : t<u) (no : ¬UsesAfter X u i P.n) (hi : ¬Capped X u m P.n) :
    let Y := X.stitch (P.prolong m t u d z s (P.capAt i m u)) P.n
    X ≈ʳ Y ∧ Y.Marked :=
  ⟨⟨p.sealedUpper w tu no hi (p.replacement w.ui) (p.prolongSlot w.ui),
    p.longBound w (.inr hi)⟩,w.marked (p.replacement w.ui)⟩

end BM.Table
