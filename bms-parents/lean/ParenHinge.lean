import ParenSplit
/-!
A continuation may refer to its anchor through row s even when the
two anchors agree only below s. A surviving ancestor path at row s
suffices to establish markedness on the modified side.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat}

structure Hinge (P Q : Table h) (a s p q : Nat) : Prop where
  left : a ≤ p
  right : a ≤ q
  le : p ≤ P.n
  ge : q ≤ Q.n
  len : P.n-p = Q.n-q
  fixed : ∀ {x r}, Safe a (s-1) r x → P.p x r = Q.p x r
  tail : ∀ {u}, 0 < u → q+u ≤ Q.n → ∀ r, 0 < r →
    Link a s p q r (P.p (p+u) r) (Q.p (q+u) r)

namespace Hinge

theorem size (d : Hinge P Q a s p q) : P.n+q = Q.n+p := by
  have := d.le
  have := d.ge
  have := d.len
  omega

theorem flip (d : Hinge P Q a s p q) : Hinge Q P a s q p :=
  ⟨d.right,d.left,d.ge,d.le,d.len.symm,fun e => (d.fixed e).symm,
    fun hu hv r hr => (d.tail hu (by have := d.size; omega) r hr).symm⟩

theorem keep (d : Hinge P Q a s p q) (z : Nat) :
    Hinge (P.take (p+z)) (Q.take (q+z)) a s p q := by
  have := d.size
  have := d.ge
  have := d.left
  have := d.right
  refine ⟨d.left,d.right,by rw [take_n];omega,by rw [take_n];omega,
    by rw [take_n,take_n];omega,?_,?_⟩
  · intro x r he
    have := he.le
    rw [P.take_p (by omega : x ≤ p+z),Q.take_p (by omega : x ≤ q+z),d.fixed he]
  intro u hu hv r hr
  rw [take_n] at hv
  rw [P.take_p (by omega : p+u ≤ p+z),Q.take_p (by omega : q+u ≤ q+z)]
  exact d.tail hu (by omega) _ hr


theorem linked (d : Hinge P Q a s p q) (hy : y ≤ Q.n) (hr : 0 < r)
    (bridge : Chain P s (P.p a s) (Q.p a s))
    (link : Link a s p q r x y) (target : Link a s p q r i j)
    (c : Chain Q r y j) : Chain P r x i := by
  induction c generalizing x with
  | refl =>
    rw [link.unique target d.left d.right]
    exact .refl _
  | @step y j e ih =>
    have hx : ∃ z, Link a s p q r z (Q.p y r) ∧ Chain P r x z := by
      rcases link with ⟨rfl,he⟩|⟨w,hw,rfl,rfl⟩
      · refine ⟨_,Link.fixed ?_,?_⟩
        · by_cases e : x = 0
          · rw [e,Q.zero];exact .zero _ _ _
          exact .inl (Nat.lt_of_lt_of_le (Q.lt (by omega) _) he.le)
        by_cases f : Safe a (s-1) r x
        · rw [←d.fixed f]; exact .one _ _ _
        have k : x = a ∧ r = s := by unfold Safe at *;omega
        rw [k.1,k.2];exact .step bridge
      exact ⟨_,d.tail hw hy r hr,.one _ _ _⟩
    obtain ⟨z,l,h⟩ := hx
    exact h.trans (ih (Nat.le_trans (Q.le _ _) hy) l target)

theorem marked (d : Hinge P Q a s p q) (hq : Q.Marked) (hp : (P.take p).Marked)
    (bridge : Chain P s (P.p a s) (Q.p a s)) :
    P.Marked := by
  intro x hx r
  by_cases hi : x ≤ p
  · rw [← P.take_p hi,← P.take_p hi]
    exact (hp x (by rw [take_n]; omega) r).pre (P.take_pre _) (by
      rw [take_n];have := (P.take p).le x r;omega)
  by_cases hr : r = 0
  · subst r
    apply Chain.base
    rw [P.base]
    have := P.lt (by omega : 0 < x) (0+1)
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ x by omega)
  have hu : 0 < u := by omega
  have hq' : q+u ≤ Q.n := by have := d.size; omega
  exact d.linked (Nat.le_trans (Q.le _ _) hq') (by omega) bridge
    (d.tail hu hq' r (by omega)) ((d.tail hu hq' (r+1) (by omega)).lower (by omega))
    (hq _ hq' _)

theorem drop (d : Hinge P Q a s p q) (h : q < Q.n) : Hinge P.drop Q.drop a s p q := by
  have f := d.keep (Q.n-q-1)
  have := d.size
  rw [show p+(Q.n-q-1) = P.n-1 by omega,show q+(Q.n-q-1) = Q.n-1 by omega] at f
  exact f

theorem last (d : Hinge P Q a s p q) (h : q < Q.n) (hr : 0 < r) :
    Link a s p q r (P.p P.n r) (Q.p Q.n r) := by
  have := d.size
  have e := d.tail (by omega : 0 < Q.n-q) (by omega) r hr
  rw [show p+(Q.n-q) = P.n by omega,show q+(Q.n-q) = Q.n by omega] at e
  exact e

theorem top (d : Hinge P Q a s p q) (h : q < Q.n) : P.top = Q.top := by
  apply P.control_unique
  · by_cases ht : Q.top = 0
    · exact .inl ht
    have hu : 0 < Q.top := Nat.pos_of_ne_zero ht
    exact .inr (Nat.ne_of_gt ((d.last h hu).pos.mpr (Nat.pos_of_ne_zero (Q.at_control ht))))
  intro r hr
  have e := (d.last h (by omega : 0 < r)).pos
  rw [top_zero hr] at e
  omega

theorem live (d : Hinge P Q a s p q) (h : q < Q.n) (hl : Q.Live) : P.Live := by
  unfold Live
  rw [d.top h]
  exact hl

theorem roots (d : Hinge P Q a s p q) (h : q < Q.n) (hl : Q.Live) :
    Link a s p q Q.top P.root Q.root := by
  rw [(d.live h hl).root_eq,hl.root_eq,d.top h]
  exact d.last h hl

theorem inner_roots (d : Hinge P Q a s p q) (h : q < Q.n)
    (hl : Q.Live) (hu : q < Q.root) :
    ∃ t, 0 < t ∧ P.root = p+t ∧ Q.root = q+t ∧ P.w = Q.w := by
  have := d.right
  have := d.size
  rcases d.roots h hl with ⟨e,sa⟩|⟨t,ht,hp,hq⟩
  · have := sa.le; omega
  exact ⟨t,ht,hp,hq,by unfold w;omega⟩

theorem inner_turn (d : Hinge P Q a s p q) (h : q < Q.n)
    (hl : Q.Live) (hu : q < Q.root) : Hinge P.turn Q.turn a s p q := by
  obtain ⟨t,ht,hp,hq,hw⟩ := d.inner_roots h hl hu
  have hpl := d.live h hl
  have := d.size
  have := d.left
  have := d.right
  refine ⟨d.left,d.right,by rw [turn_n];omega,by rw [turn_n];omega,
    by rw [turn_n,turn_n];omega,?_,?_⟩
  · intro x r he
    have := he.le
    rw [turn_old (by omega : x < P.n),turn_old (by omega : x < Q.n),d.fixed he]
  intro u hu' hv r hr
  rw [turn_n] at hv
  rcases Nat.lt_trichotomy (q+u) Q.n with lt|eq|gt
  · rw [turn_old (by omega : p+u < P.n),turn_old lt]
    exact d.tail hu' (by omega) r hr
  · rw [show p+u=P.n by omega,eq,hpl.turn_seam,hl.turn_seam,seam,seam,d.top h]
    by_cases e : r < Q.top
    · rw [if_pos e,if_pos e]
      exact d.last h hr
    rw [if_neg e,if_neg e,hp,hq]
    exact d.tail ht (by have := hl.lt;omega) _ hr
  have hw' := hl.root_w
  let v := u-Q.w
  have v1 : t < v := by unfold v;omega
  have v2 : q+v ≤ Q.n := by unfold v;omega
  have f := d.tail (by omega : 0 < v) v2 r hr
  rw [show p+u=p+v+P.w by unfold v;omega,show q+u=q+v+Q.w by unfold v;omega,
    hpl.turn_copy (by omega : P.root < p+v) (by omega),
    hl.turn_copy (by omega : Q.root < q+v) v2,hp,hq,hw]
  exact f.inner_move d.left d.right ht _

end Hinge
end BM.Table
