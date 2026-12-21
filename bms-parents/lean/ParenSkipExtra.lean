import ParenSkipPatch
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- A possible tree after a raised root. Its external targets are
either the skipped address, or older targets of the original tree. -/
structure ExtraPart (P Q : Table h) (x b m u q : Nat) : Prop where
  ext : ∀ ⦃y r⦄, b<y → y≤q → 0<r → Q.p y r≤b →
    (Q.p y r=u ∧ r≤m) ∨ (Q.p y r<u ∧ (0<Q.p y r → ∃ z, b<z ∧ z<x ∧ P.p z r=Q.p y r))
  calm : ∀ ⦃i y⦄, u<i → i<b → b<y → y≤q → Calm Q i y
  inside : ∀ ⦃i s d l⦄, 0<i → i<b → Incident Q i s d l → b<l → l≤q → Interior Q i d l

theorem ExtraPart.empty : ExtraPart P Q x b m u b :=
  ⟨fun _ _ h e => False.elim (by omega),fun _ _ _ _ h e => False.elim (by omega),
   fun _ _ _ _ _ _ _ h e => False.elim (by omega)⟩

namespace SkipPatch
variable (w : SkipPatch P Q x b m u p q f)
include w

theorem orig (v : ExtraPart P Q x b m u q) (by0 : b≤y) (yq : y≤q) (hr : 0<r)
    (lo : 0<Q.p y r) (hi : Q.p y r<b) : Origin P (b-1) (Q.p y r) r := by
  have bn := w.bn;have bx := w.bx;have n := w.le
  have e : Seen P (b-1) b := .of_gt (by omega) w.crown.le
  rcases Nat.eq_or_lt_of_le by0 with l|l
  · subst y
    by_cases s : r<m
    · exact .atSite e (w.hinge.same (Nat.le_refl _) s)
    rcases w.choice with ⟨hit,c,_⟩|⟨_,_,t,z,_,g⟩
    · have eq : r=m := Nat.le_antisymm (Nat.le_of_not_gt (fun h => Nat.ne_of_gt lo (c h))) (by omega)
      exact ⟨x,m,.of_gt (by omega) n,by omega,by rw [eq,hit,w.edge]⟩
    exact .atSite (e.path (w.ascend.trans z.route.front)) (g (by omega)).symm
  rcases v.ext l yq hr (Nat.le_of_lt hi) with ⟨h,a⟩|⟨_,old⟩
  · exact ⟨x,m,.of_gt (by omega) n,a,w.edge.trans h.symm⟩
  obtain ⟨z,bz,zx,g⟩ := old lo
  exact .atSite (.of_gt (by omega) (by omega)) g

theorem prov (v : ExtraPart P Q x b m u q) : Provenance P Q (b-1) q := by
  have := w.bn
  constructor
  · intro y g k lo hi
    obtain ⟨z,r,s,t,h⟩ := w.orig (r := 1) v (by omega) k (by omega) lo (by omega)
    rw [←h]
    have zn : z≤P.n := by obtain ⟨_,_,n,e⟩ := s;exact Nat.le_trans e.le n
    exact s.path (w.mp.first zn t)
  intro y r g k hr lo hi
  exact w.orig v (by omega) k (by omega) lo (by omega)

theorem history (v : ExtraPart P Q x b m u q) (z : Bed P i t) (tb : t<b) :
    History P Q (b-1) b p q i t :=
  w.fringe.simple (Nat.sub_add_cancel w.bn).symm (w.prov v) z.pos z.wall (by omega)

theorem silent (v : ExtraPart P Q x b m u q) (ui : u<i) (by0 : b<y)
    (yq : y≤q) (hr : 0<r) (hi : Q.p y r≤b) : Q.p y r<i := by
  have := w.ub
  rcases v.ext by0 yq hr hi with k|k <;> omega

end SkipPatch

end BM.Table
