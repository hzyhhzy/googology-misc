import ParenInBounds
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

def joinEnds (p q : Nat) (g f : Nat → Nat) (i : Nat) :=
  if i≤q then g i else q+(f (p+(i-q))-p)

def joinColors (p q : Nat) (H F : Nat → Nat) (i : Nat) :=
  if i≤q then H i else F (p+(i-q))

theorem joinEnds.after (hu : 0<u) : joinEnds p q g f (q+u)=q+(f (p+u)-p) := by
  rw [joinEnds,if_neg (by omega),Nat.add_sub_cancel_left]

theorem joinColors.after (hu : 0<u) : joinColors p q H F (q+u)=F (p+u) := by
  rw [joinColors,if_neg (by omega),Nat.add_sub_cancel_left]

structure Layout (Q : Table h) (q : Nat) (g H : Nat → Nat) : Prop where
  house : ∀ ⦃i⦄, 0<i → i≤q → Housed Q g i
  closed : ClearAt g q
  block : ∀ ⦃i j⦄, 0<i → i<j → j≤q → j≤g i → H i=H j
  aux : ∀ ⦃i j⦄, 0<i → i<j → j≤q → g i<j → H i=H j → Auxiliary Q j

theorem Housed.map (u : Housed P f j) (l : f j≤a)
    (v : ∀ ⦃i⦄, 0<i → i≤a → g i=f i) : Housed P g j := by
  obtain ⟨i,ij,jt,b,e⟩ := u.atEnd
  refine ⟨i,f j,ij,jt,b,?_⟩
  intro y hy yh
  rw [v (Nat.lt_of_lt_of_le b.pos hy) (by omega : y≤a),e hy yh]

theorem Parallel.auxiliary {L : Nat → Nat → Prop} (w : Parallel P Q p q L)
    (hu : 0<u) (n : q+u≤Q.n) (v : Auxiliary P (p+u)) : Auxiliary Q (q+u) :=
  ⟨by rw [←w.ctrl hu n];exact v.short,w.cap hu v.unused⟩

theorem Auxiliary.of_first (m : P.Marked) (l : P.control i≤1)
    (no : ∀ ⦃x⦄, i<x → x≤P.n → P.p x 1≠i) : Auxiliary P i := by
  refine ⟨l,?_⟩
  intro x r ix n hr e
  have t := m.first n hr
  rw [e] at t
  obtain ⟨y,c,h,a⟩ := t.direct ix
  exact no h (Nat.le_trans c.le n) a

namespace Fringe
variable (w : Fringe P Q a b p q)
include w

theorem earlyAux (v : Provenance P Q a q) (hi : 0<i) (ia : i≤a) (z : Auxiliary P i) :
    Auxiliary Q i := by
  apply Auxiliary.of_first w.mq (by rw [←w.sameCtrl ia];exact z.short)
  intro x ix n e
  by_cases xa : x≤a
  · rw [←w.past xa] at e
    exact z.unused ix (Nat.le_trans xa (Nat.le_trans w.ap w.le)) (by omega) e
  by_cases xq : x≤q
  · have seen := v.first (by omega : a<x) xq (by omega) (by omega)
    rw [e] at seen
    obtain ⟨_,l,n,c⟩ := seen
    exact z.leaf (by omega) n c
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
  have eq := (w.eq (w.edge (by omega) n (by omega : 0<1)) (.fixed ia)).mpr e
  exact z.unused (by have := w.ap;omega : i<p+k) (by have := w.size;omega) (by omega) eq

end Fringe

end BM.Table
