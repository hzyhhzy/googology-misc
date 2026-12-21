import ParenClamp
/-!
The generator need only be a genuine descendant. Comparison
within the one descent tree supplies the required terms.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}
variable [R : Rank h]
include R

theorem Desc.reach (w : Desc P X) (l : P.Live) (ne : P≠X) (hx : X.n≤k) :
    Desc (P.expand k) X := by
  rcases (expand_desc l.npos k).compare w with e|e
  · exact e
  by_cases h : X=P.expand k
  · rw [h];exact .refl _
  exact False.elim (w.term ne hx (e.lex h))

theorem Desc.offer (path : Desc P X) (ha : P.n ≤ X.n)
    (strict : X.take P.n ≺ₗ P) (same : SameLow (X.take P.n) P s) :
    Offer P X s X.n := by
  induction P using (Below.wellFounded h).induction with
  | h P ih =>
    have len : (X.take P.n).n = P.n := Nat.min_eq_left ha
    obtain ⟨i,r,d⟩ : ∃ i r, Diff (X.take P.n) P i r := ⟨_,_,strict.difference (Nat.le_of_eq len.symm)⟩
    have e : i = P.n := by
      rcases Nat.eq_or_lt_of_le d.right with eq|lt
      · exact eq
      exact False.elim ((Nat.ne_of_lt d.lt) (same.past (by omega) _))
    subst i
    have ht : s < P.top := by
      have := d.top_le
      by_cases hr : r ≤ s
      · have y := same.low hr;rw [len] at y
        exact False.elim ((Nat.ne_of_lt d.lt) y)
      omega
    have live := d.live
    have lex := (d.leftExt (X.take_pre _)).lex
    have desc := path.reach live (Ne.symm lex.ne) (Nat.le_refl _)
    have big := live.lower_pre (show 0 < X.n by have := live.npos;omega)
    rcases lex_total (X.take P.n) P.lower with lt|eq|lt
    · have below : Desc P.lower X := by
        rcases live.lower_desc.compare path with a|a
        · exact a
        have d := lt.difference (by rw [live.lower_n,len];omega)
        exact False.elim (a.noLess (d.leftExt (X.take_pre _)).lex)
      refine .lower ht (ih _ ((Fall.lower live).desc.strict live.lower_diff.lex.ne.symm)
        below (by rw [live.lower_n];exact ha) ?_ ?_)
      · rw [live.lower_n];exact lt
      rw [live.lower_n]
      exact same.trans (live.low_common ht).flip
    · exact .direct ht (by have := live.npos;omega) eq desc
    have d := lt.difference (by rw [live.lower_n,len];omega)
    exact False.elim (desc.noLess ((d.leftExt big).rightExt (X.take_pre _)).lex)

end BM.Table
