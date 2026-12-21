import ParenCoordinate
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {L M : Nat → Nat → Prop}

namespace Parallel
variable (w : Parallel P Q p q L)
include w

theorem flip : Parallel Q P q p (fun y x => L x y) :=
  ⟨w.toCoordinate.flip,w.ge,w.le,w.size.symm,fun _ _ u v r => w.edge u (by have := w.size;omega) r⟩

theorem after (hl : q+u≤Q.n) : Parallel P Q (p+u) (q+u) L :=
  ⟨w.toCoordinate.after u,by have := w.size;omega,hl,by have := w.size;omega,by
    intro v r hv h hr
    rw [Nat.add_assoc] at h
    rw [Nat.add_assoc,Nat.add_assoc]
    exact w.edge (by omega) h hr⟩

theorem keep (u : Nat) : Parallel (P.take (p+u)) (Q.take (q+u)) p q L := by
  have := w.size
  refine ⟨w.toCoordinate,by rw [take_n];have := w.le;omega,
    by rw [take_n];have := w.ge;omega,by rw [take_n,take_n];omega,?_⟩
  intro v r hv h hr
  rw [take_n] at h
  rw [P.take_p (by omega : p+v≤p+u),Q.take_p (by omega : q+v≤q+u)]
  exact w.edge hv (by omega) hr

theorem edgeAt (ij : L i j) (hi : p<i) (hj : j≤Q.n) (hr : 0<r) :
    L (P.p i r) (Q.p j r) := by
  have t := w.shift ij hi
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
  rw [Nat.add_sub_cancel_left] at t
  subst j;exact w.edge (by omega) hj hr

theorem path (i' : L i j) (y' : L x y) (hx : p<x) (hj : j≤Q.n)
    (hr : 0<r) (c : Chain P r i x) : Chain Q r j y := by
  induction c generalizing j with
  | refl =>
    rw [(w.eq i' y').mp rfl];exact .refl _
  | @step i x t ih =>
    have := t.le;have := P.le i r
    exact .step (ih (w.edgeAt i' (by omega) hj hr) y' hx (Nat.le_trans (Q.le _ _) hj))

theorem ctrl (hu : 0<u) (hn : q+u≤Q.n) :
    P.control (p+u)=Q.control (q+u) := by
  apply P.control_unique
  · by_cases e : Q.control (q+u)=0
    · exact .inl e
    exact .inr fun h => Q.at_control e ((w.eq (w.edge hu hn (by omega)) w.zero).mp h)
  intro r hr
  exact (w.eq (w.edge hu hn (by omega)) w.zero).mpr (Q.above_control hr)

theorem addEdge (hu : 0<u) (hn : q+u+t≤Q.n) (hr : 0<r) :
    L (P.p (p+u+t) r) (Q.p (q+u+t) r) := by
  rw [Nat.add_assoc] at hn
  rw [Nat.add_assoc,Nat.add_assoc];exact w.edge (by omega) hn hr

theorem last (nt : q<Q.n) (hr : 0<r) : L (P.p P.n r) (Q.p Q.n r) := by
  have g := w.edge (by omega : 0<Q.n-q) (by omega) hr
  rw [show p+(Q.n-q)=P.n by have := w.size;omega,Nat.add_sub_of_le (Nat.le_of_lt nt)] at g
  exact g

end Parallel

end BM.Table
