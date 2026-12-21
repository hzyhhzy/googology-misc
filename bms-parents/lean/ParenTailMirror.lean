import ParenParallelScreen
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {L M : Nat → Nat → Prop}

/-- Beyond corresponding cuts, preserve the internal addresses, the
references to a distinguished root, and the final positive row. -/
structure TailMirror (P Q : Table h) (i j p q : Nat) : Prop where
  left : Wall P i p
  right : Wall Q j q
  size : P.n+q=Q.n+p
  body : ∀ ⦃u v r⦄, 0<u → q+u≤Q.n → 0<v → 0<r →
    (P.p (p+u) r=p+v ↔ Q.p (q+u) r=q+v)
  hit : ∀ ⦃u r⦄, 0<u → q+u≤Q.n → 0<r → (P.p (p+u) r=i ↔ Q.p (q+u) r=j)
  ctrl : ∀ ⦃u⦄, 0<u → q+u≤Q.n → P.control (p+u)=Q.control (q+u)

theorem Parallel.mirror (w : Parallel P Q p q L) (ij : L i j)
    (l : Wall P i p) (r : Wall Q j q) : TailMirror P Q i j p q :=
  ⟨l,r,w.size,fun _ _ _ h u v k => w.eq (w.edge h u k) (w.atPos v),
    fun _ _ h u k => w.eq (w.edge h u k) ij,fun _ => w.ctrl⟩

theorem Parallel.inner (w : Parallel P Q p q L) (hu : 0<u) (n : q+u≤Q.n) :
    TailMirror P Q (p+u) (q+u) (p+u) (q+u) :=
  (w.after n).mirror (w.atPos hu) (Wall.start _ (by have := w.size;omega)) (Wall.start _ n)

namespace TailMirror
variable (w : TailMirror P Q i j p q)
include w

theorem flip : TailMirror Q P j i q p :=
  ⟨w.right,w.left,w.size.symm,fun _ _ _ a b c d => (w.body a (by have := w.size;omega) c d).symm,
   fun _ _ a b c => (w.hit a (by have := w.size;omega) c).symm,
   fun _ a b => (w.ctrl a (by have := w.size;omega)).symm⟩

theorem wall (c : Wall P i (p+u)) : Wall Q j (q+u) := by
  have := w.size;have := c.le;have := w.right.base
  refine ⟨by omega,by omega,?_⟩
  intro y hy n e
  by_cases lo : Q.p y 1≤q
  · exact w.right.edge (by omega) n lo
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : q≤Q.p (q+v) 1)
  have s := (w.body (by omega) n (by omega : 0<t) (by omega : 0<1)).mpr ht
  have := c.edge (by omega : p+u<p+v) (by omega) (by omega)
  have := w.left.base
  omega

theorem cap (c : Capped P i s (p+u)) : Capped Q j s (q+u) := by
  intro y r hy n hr eq
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
  exact c (by omega : p+u<p+v) (by have := w.size;omega) hr
    ((w.hit (by omega) n (by omega)).mpr eq)

theorem last (c : LastSpan P i s (p+u) (p+v)) : LastSpan Q j s (q+u) (q+v) := by
  have l := w.wall c.left
  have d := w.wall c.right
  refine ⟨l,d,between_walls l d (by have := c.span.lt;omega) ?_,?_,w.cap c.capped⟩
  · intro y hy uy e
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
    have := c.span.force (w.flip.wall e) c.left.base (by omega)
    omega
  obtain ⟨y,r,hy,n,hr,eq⟩ := c.hit
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p≤y)
  exact ⟨q+t,r,by omega,by omega,hr,(w.hit (by omega) (by have := d.le;omega : q+t≤Q.n)
    (by omega)).mp eq⟩
end TailMirror

end BM.Table
