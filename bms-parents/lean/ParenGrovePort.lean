import ParenGroveCopy
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]
namespace Transplant
variable (w : Transplant P Q Y U A V x b m u t k y v s)
include w

theorem reading (hi : 0<i) (iv : i≤v) (hr : 0<r) :
    V.p (Y.n-1+i) r=squash u (k+1) (Y.n-(k+1)) (A.p (k+i) r) ∧
    Clean u b (k+1) (A.p (k+i) r) := by
  have c := w.part.actual
  have g := w.rc.ub;have := w.kn
  rw [w.retained hi iv]
  by_cases a : i=v ∧ s≤r
  · obtain ⟨rfl,l⟩ := a
    rcases Nat.eq_or_lt_of_le l with e|e
    · rw [←e,c.hit,w.cut.hit,squash_mid (Nat.le_of_lt g) (by omega)]
      exact ⟨rfl,.inr (.inl rfl)⟩
    rw [c.zero e,w.cut.above e,squash_lt (by omega) w.rc.ux]
    exact ⟨rfl,.inl w.rc.ux⟩
  have low : k+i=k+v → r<s := by omega
  have eq : A.p (k+i) r=Y.p (k+i) r := by
    rcases Nat.eq_or_lt_of_le iv with e|e
    · rw [e];exact w.cut.below (by omega)
    exact w.cut.early (by omega) r
  rw [eq]
  refine ⟨c.read (by omega) (by omega) hr low,?_⟩
  rcases w.part.clean (by omega) (by omega) hr low with z|z
  · exact .inl (Nat.lt_of_lt_of_le z w.part.tu)
  exact .inr z

theorem edge (hi : 0<i) (iv : i≤v) (hr : 0<r) :
    Port (u-1) b k b (A.p (k+i) r) (Q.p (b+i) r) := by
  have ub := w.rc.ub;have hu := w.rc.ux;have kn := w.kn
  have a := w.full hi (by have := w.span;omega) hr
  obtain ⟨e,t⟩ := w.reading hi iv hr
  rw [e] at a
  rcases t with l|f|g
  · rw [squash_lt (by omega) l] at a
    exact .inl ⟨(a.same (by omega)).1,by omega⟩
  · rw [f,squash_mid (by omega : u≤b) (by omega : b<k+1)] at a
    exact .inr (.inl ⟨f,by have := (a.same (by omega)).1;omega,by omega,by omega⟩)
  rw [squash_hi _ _ g] at a
  rcases a with ⟨_,h⟩|⟨j,bj,p0,z0⟩
  · have := h.le;omega
  exact .inr (.inr ⟨j,bj,by omega,z0⟩)

theorem parallel : Parallel A (Q.take (b+v)) k b (Port (u-1) b k b) := by
  have := w.rc.ub;have := w.kn;have := w.count;have := w.cut.length
  refine ⟨Port.coordinate (by omega) (by omega) (by omega),by omega,by omega,by omega,?_⟩
  intro i r hi n hr
  rw [Q.take_p (by omega : b+i≤b+v)]
  exact w.edge hi (by omega) hr

theorem block : LocalBlock Q (b+1) (b+v) := by
  have kn := w.kn
  have g := w.cut.tree w.part.arm.gt w.part.dz
    (fun _ a c => w.part.tree a (by omega))
  exact (w.parallel.localBlock (by omega : 0<1) g).copy
    (by rw [take_take,Nat.min_self])

end Transplant

end BM.Table
