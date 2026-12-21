import ParenHighestUse
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- Two insertions using the same reference in the continuation.
Both times the old address is unchanged. -/
def nestedCopy (A : Table h) (u r : Nat) :=
  (A.fullCopy u r 1).fullCopy u r 1

theorem CopyAt.nextCopy (w : CopyAt A u r) : CopyAt (A.fullCopy u r 1) u r :=
  ⟨w.mark,w.pos,Nat.le_trans w.le w.pre.le,w.row,w.hh⟩

theorem CopyAt.nested (w : CopyAt A u r) : Pre A (A.nestedCopy u r) :=
  w.pre.trans w.nextCopy.pre

theorem CopyAt.readDouble (w : CopyAt A u r) (v : Positioned (A.nestedCopy u r) V u r k f)
    (h : 1<r) :
    ∃ a b, DoubleCopy (V.take (A.n+k)) V (f u) r a b := by
  have l := w.le
  have c := w.nextCopy
  have p := c.le
  have e := v.restrict c.pre p
  have x := w.one.readCopy w.pre e (by omega) w.row
  have b := c.one.readCopy c.pre v (by omega) w.row
  rw [take_take,Nat.min_eq_right (by have := (w.pre (k:=1)).le;omega :
    A.n+k≤(A.fullCopy u r 1).n+k)] at x
  rw [v.atEnd]
  exact ⟨_,_,x.double b (take_pre_of_le _ (by have := (w.pre (k:=1)).le;omega))
    (V.take_pre _) h (by rw [(v.restrict w.nested w.le).len];omega) (by omega)⟩

theorem DirectUse.double [R : Rank h] (w : DirectUse X u r A.n) (d : Detached X u r A.n)
    (mx : X.Marked) (e : Pre A X) (c : CopyAt A u r) :
    ∃ Y, Pre (A.nestedCopy u r) Y ∧ Slot X Y u r A.n (A.nestedCopy u r).n ∧
      Y.Marked ∧ Y ≼ʳ X := by
  obtain ⟨B,p,s,m,z⟩ := w.insert d mx e c
  obtain ⟨V,q,b,g,y⟩ := (w.through s c.row).insert s.flip.detached m p c.nextCopy
  exact ⟨V,q,s.trans b,g,y.trans z⟩

end BM.Table
