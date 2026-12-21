import ParenSkip
/-!
When the last crossed interval ends at x it is a tree. One
can keep a lowered copy of that tree before the original.
Only its first-row edges must remain unchanged.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat}

theorem Focus.inside (w : Focus P x) (first : Nearby P x 1) (hi : i < y)
    (hy : y ≤ x) (hz : i < z) (le : z ≤ y) (c : Chain P 1 y i) :
    i ≤ P.p z 1 := by
  rcases Nat.eq_or_lt_of_le hy with e|l
  · subst y
    have p := c.next (Nat.ne_of_gt hi)
    rcases Nat.eq_or_lt_of_le le with f|g
    · rw [f];exact p.le
    unfold Nearby at first
    rw [show 1-1=0 by omega,P.base] at first
    have d := w.forest (by omega : x-1 < x) (first.trans p) (Nat.le_of_lt hz) (by omega : z ≤ x-1)
    exact (d.next (Nat.ne_of_gt hz)).le
  exact ((w.forest l c (Nat.le_of_lt hz) le).next (Nat.ne_of_gt hz)).le

theorem Focus.inside_span (w : Focus P x) (first : Nearby P x 1)
    (z : Span P p x) (hi : p+1 < i) (hi' : i ≤ x) : p < P.p i 1 := by
  obtain ⟨j,hj,ju,a,b⟩ := z.cross (by omega : p < i-1) (by omega)
  have e := w.inside first (by omega : P.p j 1 < j) ju (by omega : P.p j 1 < i)
    (by omega) (.one _ _ _)
  omega

theorem Focus.twig (w : Focus P x) (first : Nearby P x 1) (z : Span P p x) :
    Twig (P.take x) p := by
  apply Twig.of_chain (by rw [w.len];exact z.lt)
  intro i hi hu
  rw [w.len] at hu
  rw [P.take_p hu]
  exact w.inside_span first z hi hu

variable [R : Rank h]

theorem Focus.store_fall (w : Focus P x) (first : Nearby P x 1)
    (z : Span P p x) (d : Fall (P.take x) X) (ne : P.take x ≠ X)
    (one : X.p x 1 = P.p x 1) : Stored P p X := by
  let Y := P.take x
  have ln : Y.n = x := w.len
  have le : X.n = x := d.size.trans ln
  have px := z.lt
  have h : ∀ i, i ≤ x → X.p i 1 = Y.p i 1 := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with e|e
    · rw [e,one];exact (P.take_p (Nat.le_refl _) _).symm
    exact d.old (by rw [w.len];exact e) _
  have int : ∀ i, p+1 < i → i ≤ X.n → p < X.p i 1 := by
    intro i hi hu
    rw [h i (by omega)]
    unfold Y;rw [P.take_p (by omega : i ≤ x)]
    exact w.inside_span first z hi (by omega)
  have prev := d.common.flip.prefixEq (by omega : p < X.n)
  have s : Sibling X Y p :=
    ⟨prev,w.mp.take _,.of_chain (by omega) int,w.twig first z,h _ (by omega),int,d.desc,ne⟩
  have front : Pre (P.take p) X := by
    unfold Y at prev
    rw [take_take,Nat.min_eq_right (by omega : p ≤ x)] at prev
    rw [←prev];exact X.take_pre _
  have mp := w.mp
  have mx := (mp.take _).desc d.desc
  refine ⟨front,mx,?_⟩
  have lp := Nat.le_trans (Nat.le_of_lt px) w.le
  have slot := insert_slot front lp
  apply (s.rebased slot (insert_marked front lp mx mp) mp
    (by rw [(X.insert_pre P p).take_eq];exact Rebase.id _ (by omega))
    (Rebase.id Y (by omega)) w.le (fun _ _ => rfl)).1

theorem Skip.store (w : Skip P x b r u) (z : Span P p x) :
    Stored P p (P.take x).lower := by
  have ht := w.top
  have one := w.row
  have hl : (P.take x).Live := by unfold Live;omega
  apply w.store_fall (w.early _ (by omega) w.row) z (Fall.lower hl) hl.lower_diff.lex.ne.symm
  have f := hl.lower_parent (by omega : 1 < (P.take x).top)
  rw [w.len,P.take_p (Nat.le_refl _)] at f;exact f

theorem Skip.high (w : Skip P x b r u) (z : Segment P b x p l)
    (e : Aimed P Q b r u p) (active : x < l ∨ r < (P.take x).top) :
    P ≈ʳ Q := by
  have bx := w.bx
  refine ⟨e.lower (w.before z.gt),?_⟩
  rcases Nat.eq_or_lt_of_le z.le with eq|lt
  · subst l
    have hi := active.resolve_left (by omega)
    have hl : (P.take x).Live := by unfold Live;omega
    have ln := w.len
    have len := hl.lower_n.trans ln
    have hit : ∀ i, i ≤ x → ∀ s, s ≤ r → (P.take x).lower.p i s = P.p i s := by
      intro i hi' s hs
      rcases Nat.eq_or_lt_of_le hi' with eq|lt
      · have q := hl.lower_parent (by omega : s < (P.take x).top)
        rw [ln,P.take_p (Nat.le_refl _)] at q;rw [eq,q]
      rw [lower_old (by omega : i < (P.take x).n),P.take_p hi']
    apply e.upper (w.store z.twig)
    · intro s hs;rw [len]
      exact (w.under hs).same (fun i _ hi => hit i hi s (Nat.le_of_lt hs))
    rw [len,←w.edge,←hit _ (Nat.le_refl x) _ (Nat.le_refl r)]
    exact .one _ _ _
  apply e.upper (Stored.span z.twig w.mp (Nat.le_of_lt z.gt) lt)
  · intro s hs;rw [w.len]
    exact (w.under hs).cut (P.take_pre x) (Nat.le_of_eq w.len.symm)
  rw [w.len,←w.edge,←P.take_p (Nat.le_refl x)]
  exact .one _ _ _

end BM.Table
