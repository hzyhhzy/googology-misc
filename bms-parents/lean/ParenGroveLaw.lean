import ParenGrovePort
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]
namespace Transplant
variable (w : Transplant P Q Y U A V x b m u t k y v s)
include w

theorem external (bj : b<j) (l : j≤b+v) (hr : 0<r) (low : Q.p j r≤b) :
    (Q.p j r=u ∧ r≤m) ∨ (Q.p j r<u ∧ (0<Q.p j r → ∃ z, b<z ∧ z<x ∧ P.p z r=Q.p j r)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt bj)
  have hu := w.rc.ux;have au := w.rc.ub;have kn := w.kn
  have hi : 0<i := by omega
  have iv : i≤v := by omega
  have a := (w.full hi (by have := w.span;omega) hr).symm.same low
  rcases w.edge hi iv hr with ⟨e,n⟩|⟨_,f,_⟩|⟨_,_,_,_⟩
  · refine .inr ⟨by omega,?_⟩
    intro pos
    have f := w.cut.extOld (by omega : k+i≤k+v) (by omega : 0<A.p (k+i) r) (by omega)
    have a : k+i<Y.n := by
      by_cases z : k+i=k+v
      · rw [z] at f e n
        have low : r<s := by
          rcases Nat.lt_trichotomy r s with h|h|h
          · exact h
          · rw [h,w.cut.hit] at n;omega
          rw [w.cut.above h] at e;omega
        have := w.part.lowerZ low;omega
      omega
    exact ⟨k+i,by omega,by have := w.ny;omega,(w.old a r).symm.trans (f.symm.trans e)⟩
  · exact .inl ⟨by omega,a.2.limit (by omega) (by omega)⟩
  omega

theorem firstIn (bj : b<j) (l : j≤b+v) (low : b<Q.p j 1) (ik : Q.p j 1<i) (ij : i<j) :
    Q.p j 1≤Q.p i 1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt bj)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (by omega : b≤i)
  have e := w.edge (by omega : 0<a) (by omega) (by omega : 0<1)
  have t := w.edge (by omega : 0<c) (by omega) (by omega : 0<1)
  have g := w.parallel.toCoordinate
  apply (g.comp e t).mp
  exact w.cut.ord.firstSound.inside (by rw [w.cut.length];omega)
    ((g.lt e (g.atPos (by omega : 0<c))).mpr ik) (by omega)

theorem last :
    (U.n=b+v ∧ Q.control U.n=m ∧ Q.p U.n m=u) ∨
    (U.n=b+v+1 ∧ Q.control U.n=1 ∧ Q.p U.n 1=b+1) := by
  have := w.kn;have := w.span;have := w.place.size
  have endeq : Y.n-1+(U.n-b)=V.n := by omega
  have g := w.place.hinge.parallel.ctrl (by omega : 0<U.n-b) (by omega)
  rw [endeq,Nat.add_sub_of_le w.place.ge,control_eq (w.pre.eq (Nat.le_refl _))] at g
  have root (r : Nat) (hr : 0<r) : Link u m (Y.n-1) b r (V.p V.n r) (Q.p U.n r) := by
    have f := w.full (by omega : 0<U.n-b) (by omega) hr
    rw [endeq,Nat.add_sub_of_le w.place.ge] at f;exact f
  have e := w.trunk.live.root_eq
  change V.top=_ at g
  rcases w.choices with ⟨c,n⟩|⟨c,n⟩
  · have t : V.top=s := by rw [w.raw,w.part.sameTree c];exact w.part.actual.top
    obtain ⟨_,k⟩ := w.trunk.kind.resolve_right (by have := w.part.tall;omega)
    rw [t,c,k] at e
    have a := root m (by have := w.rc.row;omega)
    rw [←e] at a
    exact .inl ⟨n,g.symm.trans (t.trans c),(a.same w.place.left).1.symm⟩
  have t : V.top=1 := by
    rw [w.raw,w.part.budTree c]
    apply bud_ctrl
    · have h := w.part.actual.start;omega
    · omega
    · omega
    have := w.part.tall;have := w.part.sm;have := w.part.height;omega
  obtain ⟨_,k⟩ := w.trunk.kind.resolve_left (by have := w.rc.row;omega)
  rw [t,k] at e
  have a := root 1 (by omega)
  rw [←e] at a
  rcases a with ⟨_,d⟩|⟨j,l,f,z⟩
  · have := d.le;have := w.rc.ub;omega
  exact .inr ⟨n,g.symm.trans t,by omega⟩

end Transplant

end BM.Table
