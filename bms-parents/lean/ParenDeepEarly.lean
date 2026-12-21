import ParenDoubleBound
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Hinge.present (e : Hinge X Y i m p q) (a : p<x) (b : x≤X.n) (l : 0<r)
    (hit : X.p x r≤p) :
    ∃ y, q<y ∧ y≤Y.n ∧ Y.p y r=X.p x r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a)
  have n0 : 0<n := by omega
  have l0 : q+n≤Y.n := by have := e.size;omega
  exact ⟨_,by omega,l0,((e.tail n0 l0 r l).same hit).1.symm⟩

theorem Hinge.uses (e : Hinge X Y i m p q) (v : UsesAfter X u i p) :
    UsesAfter Y u i q := by
  obtain ⟨x,r,a,b,l,j,t⟩ := v
  obtain ⟨y,c,d,e⟩ := e.present a b l (Nat.le_trans t e.left)
  exact ⟨y,r,c,d,l,by rw [e];exact j,by rw [e];exact t⟩

variable [R : Rank h]

theorem Piece.earlyBound (p : Piece P m t u i P.n d y z s) (ui : u<i) (tu : t<u)
    (v : Replacement P A m u i) (slot : Slot (P.actualTree m t u d z s) A u m (P.n-1) i)
    (hh : m+1≤h) : RouteBound P (A.bud u (m+1)) m u i := by
  intro X V k f e mx mv x r
  have gap := p.ground.gap p.src ui
  have i0 := v.before.le
  rw [(p.ground.origin p.src ui).n] at i0
  have left := x.position gap (by rw [p.endCap.n];exact Nat.le_of_lt p.lt) m
  have Y := r.restrict (A.bud_pre _ _) (by omega)
  have right := Y.position gap i0 m
  have cut : Hinge X (V.take (A.n+k)) (i+k) m X.n (V.take (A.n+k)).n := by
    refine .empty left.target right.target ?_
    intro j r z
    rw [V.take_p (by have := z.le;omega : j≤A.n+k),e.fixed z]
  have cp : CopyAt (V.take (A.n+k)) (f u) (m+1) :=
    ⟨mv.take _,Y.pos p.up (by omega),Y.size (by omega),by omega,hh⟩
  have l := p.doubleBound ui tu v slot cut mx cp.mark left right (cp.two (by have := p.high;omega)) (by omega)
  have v0 := expand_below cp.live.npos 2
  have val := r.bud (by omega) (by omega) hh
  rw [←val] at v0
  unfold fullCopy at l
  rw [←val] at l
  exact l.trans v0.weak

end BM.Table
