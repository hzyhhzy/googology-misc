import ParenHistoryCheck
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


def Seen (P : Table h) (a y : Nat) :=
  ∃ z, a<z ∧ z≤P.n ∧ Chain P 1 z y

theorem Seen.of_gt (h : a<y) (n : y≤P.n) : Seen P a y := ⟨y,h,n,.refl _⟩

theorem Seen.path (v : Seen P a y) (l : Chain P 1 y t) : Seen P a t := by
  obtain ⟨z,h,n,e⟩ := v;exact ⟨z,h,n,e.trans l⟩

theorem Seen.edge (v : Seen P a y) : Seen P a (P.p y 1) := v.path (.one _ _ _)

theorem Seen.beyond (v : Seen P a y) (w : Wall P i d) (da : d≤a) (iy : i<y) : d<y := by
  obtain ⟨z,h,n,e⟩ := v
  exact Nat.lt_of_not_ge fun g => w.stop (by omega) n iy g e

def Origin (P : Table h) (a i r : Nat) :=
  ∃ y s, Seen P a y ∧ r≤s ∧ P.p y s=i

theorem Origin.atSite (v : Seen P a y) (e : P.p y r=i) : Origin P a i r :=
  ⟨y,r,v,Nat.le_refl _,e⟩

structure Provenance (P Q : Table h) (a q : Nat) : Prop where
  first : ∀ ⦃x⦄, a<x → x≤q → 0<Q.p x 1 → Q.p x 1≤a → Seen P a (Q.p x 1)
  high : ∀ ⦃x r⦄, a<x → x≤q → 1<r → 0<Q.p x r → Q.p x r≤a → Origin P a (Q.p x r) r

namespace Fringe
variable (w : Fringe P Q a b p q)
include w

theorem retain (v : Provenance P Q a q) (d0 : d≤a) (l : Wall P i d) : Wall Q i d := by
  have := w.ap;have := w.aq;have n := w.ge;have e := w.size
  refine ⟨l.base,by omega,?_⟩
  intro y dy yn hy
  by_cases h : y≤a
  · rw [←w.past h] at hy ⊢;exact l.edge dy (by omega) hy
  by_cases hq : y≤q
  · exact Nat.le_of_not_gt fun g => Nat.not_le_of_lt (v.first (by omega) hq (by omega)
      (by omega) |>.beyond l d0 g) hy
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
  have eq := (w.eq (w.edge (by omega) yn (by omega : 0<1)) (.fixed (Nat.le_trans hy d0))).mpr rfl
  rw [←eq];exact l.edge (by omega : d<p+u) (by omega) (by rw [eq];exact hy)

theorem quiet (v : Provenance P Q a q) (hi : 0<i) (d0 : d≤a)
    (l : Wall P i d) (hs : 0<s) (c : Capped P i s d) : Capped Q i s d := by
  have := w.ap;have := w.aq;have := w.size;have := l.base
  intro y r dy n hr hit
  by_cases h : y≤a
  · rw [←w.past h] at hit;exact c dy (by have := w.le;omega) hr hit
  by_cases hq : y≤q
  · obtain ⟨z,k,m,g,u⟩ := v.high (by omega) hq (by omega : 1<r) (by omega) (by omega)
    rw [hit] at u
    have iz := P.lt_of_ne (by omega : P.p z k≠0)
    rw [u] at iz
    have e := m.beyond l d0 iz
    obtain ⟨_,_,b,t⟩ := m
    exact c e (Nat.le_trans t.le b) (by omega) u
  exact w.later (by omega) d (by omega) c (by omega) n hr hit

end Fringe

end BM.Table
