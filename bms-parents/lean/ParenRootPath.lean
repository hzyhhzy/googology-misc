import ParenEcho
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- The conditions on the edited part used to transport tests on
unchanged columns. The second comparison is needed when the path
one row lower passes through the retained root. -/
structure StableRoot (P Q : Table h) (a b p q i : Nat) : Prop where
  first : a<q → i≤Q.p (a+1) 1 → b≤p ∧ P.p b 1=Q.p (a+1) 1
  rest : ∀ ⦃y⦄, a+1<y → y≤q → i≤Q.p y 1 → a+1≤Q.p y 1
  along : a<q → ∀ ⦃x r⦄, q<x → x≤Q.n → 0<r → Q.p x r=a+1 → i≤Q.p (a+1) r →
    P.p b r=Q.p (a+1) r ∧ P.p b (r+1)≤Q.p (a+1) (r+1)

namespace Fringe
variable (w : Fringe P Q a b p q)
include w

theorem rootPath (z : StableRoot P Q a b p q i) (hu : 0<u) (n : q+u≤Q.n)
    (hr : 0<r) (l : y≤q) (c : Chain Q r (q+u) y)
    (reach : Chain Q r y t) (it : i≤t) (ty : t<y) :
    (y≤a ∧ Chain P r (p+u) y) ∨
    (y=a+1 ∧ b≤p ∧ Chain P r (p+u) b ∧ P.p b (r+1)≤Q.p y (r+1)) := by
  obtain ⟨x,g,hx,k,e⟩ := c.crossed (by omega : y<q+1) (by omega)
  have xn := Nat.le_trans g.le n
  have py := e.le
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
  have d := w.flip.path (w.atPos hu) (w.atPos (by omega : 0<v)) (by omega)
    (by have := w.size;omega) hr g
  rcases w.edge (by omega) xn hr with ⟨same,cut⟩|⟨hit,eq,bp,aq⟩|⟨_,_,_,_⟩
  · have line := e.same (Q := P) (fun _ _ h => w.past (by omega) _)
    rw [←same] at line
    exact .inl ⟨by omega,d.trans (.step line)⟩
  · have root : Chain P r (p+u) b := d.trans (.step (by rw [hit];exact .refl _))
    rw [eq] at e
    have h := ((e.trans reach).next (by omega)).le
    have f := z.along aq (by omega) xn hr eq (by omega)
    rcases Nat.eq_or_lt_of_le e.le with s|s
    · exact .inr ⟨s,bp,root,by rw [s];exact f.2⟩
    have q0 := Q.lt (by omega : 0<a+1) r
    refine .inl ⟨by omega,root.trans (.step ?_)⟩
    rw [f.1]
    exact (e.next (by omega)).same (fun _ _ h => w.past (by omega) _)
  omega

end Fringe

end BM.Table
