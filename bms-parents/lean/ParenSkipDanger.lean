import ParenSkipExtra
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Forbidden.noMiddle (z : Forbidden P i t d) (it : i≤t) (ty : t<y) (yd : y<d)
    (hr : 0<r) (lo : P.p i 1≤P.p y r) (hi : P.p y r<i) : False := by
  obtain ⟨_,⟨_,_⟩|⟨_,_⟩⟩ := z.avoid (by omega) (by omega) hr lo hi <;> omega

theorem Focus.older (w : Focus P x) (v : Forbidden P i t d) (g : Bed P i t)
    (tb : t<b) (bd : b<d) (bx : b<x) (anc : Chain P 1 b z)
    (hr : 0<r) (lo : P.p i 1≤P.p z r) (high : P.p z r<i) :
    z=i ∧ P.p i r=P.p i 1 := by
  have it := g.base;have hi := g.pos;have n := w.le
  have h := v.positive hi it (by omega)
  have l := anc.le
  rcases Nat.lt_trichotomy z i with e|e|e
  · have c := w.forest bx anc (Nat.le_of_lt e) (by omega : i≤b)
    have := (c.next (by omega)).le
    have := P.lt_of_ne (by omega : P.p z r≠0)
    omega
  · subst z
    exact ⟨rfl,Nat.le_antisymm (w.mp.row_le (by omega) hr) lo⟩
  have a : t<z := Nat.lt_of_not_ge fun r => g.wall.stop tb (by omega) e r anc
  exact False.elim (v.noMiddle it a (by omega) hr lo high)

namespace SkipPatch
variable (w : SkipPatch P Q x b m u p q f)
include w

theorem risk (v : ExtraPart P Q x b m u q) (g : Bed P i t) (tb : t<b)
    (h : Forbidden P i t d) (xd : x≤d) (b0 : b≤y) (yq : y≤q)
    (hr : 0<r) (lo : Q.p i 1≤Q.p y r) (hi : Q.p y r<i) :
    p=x ∧ x=d ∧ u<i ∧ Q.p y r=Q.p i 1 ∧ (y=b → Q.control b=r) := by
  have it := g.base;have bx := w.bx;have row := w.row;have n := w.le
  rw [←w.hinge.past (by omega : i<b)] at lo ⊢
  have pos := h.positive g.pos it (by omega)
  have hit : Q.p y r=u ∧ (y=b → r=m) := by
    rcases Nat.eq_or_lt_of_le b0 with a|a
    · subst y
      by_cases k : r<m
      · rw [←w.hinge.same (Nat.le_refl b) k] at lo hi
        exact False.elim (h.noMiddle it tb (by omega) hr lo hi)
      rcases w.choice with ⟨a,c,_⟩|⟨_,_,z,l,f,e⟩
      · have eq : r=m := by
          by_cases j : m<r
          · rw [c j] at lo;omega
          omega
        exact ⟨by rw [eq,a],fun _ => eq⟩
      rw [e (by omega)] at lo hi
      obtain ⟨eq,k0⟩ := w.toFocus.older h g tb (by omega) bx (w.ascend.trans l.route.front) hr lo hi
      subst z
      have := w.mp.row_le (by omega : i≤P.n) (by omega : m≤r)
      have := w.mp.row_le (by omega : i≤P.n) (by omega : 1≤m)
      exact False.elim (f ⟨by omega,by omega⟩)
    rcases v.ext a yq hr (by omega) with ⟨e,_⟩|⟨_,old⟩
    · exact ⟨e,fun _ => by omega⟩
    obtain ⟨z,bz,zx,c⟩ := old (by omega)
    rw [←c] at lo hi
    exact False.elim (h.noMiddle it (by omega) (by omega) hr lo hi)
  obtain ⟨e,⟨_,_⟩|⟨eq,c⟩⟩ := h.avoid (by omega : i<x) xd (by omega : 0<m)
    (by rw [w.edge];omega) (by rw [w.edge];omega)
  · omega
  have px : p=x := by
    rcases w.choice with ⟨_,_,⟨y,_⟩|⟨k,_,a⟩⟩|⟨k,_,z,u₀,_,b'⟩
    · exact y
    · exact False.elim ((a.resolve_right (by omega)) (by rw [eq];exact h.right.mono (by omega) (by omega)))
    have yz : y=b := by omega
    have er := hit.2 yz
    have v0 := hit.1
    rw [yz,er,b' (Nat.le_refl _)] at v0
    have := P.lt u₀.positive m;have := u₀.route.path.le;omega
  exact ⟨px,eq,by omega,hit.1.trans (w.edge.symm.trans e),fun a =>
    (w.cover px).2.1.trans (hit.2 a).symm⟩

end SkipPatch

end BM.Table
