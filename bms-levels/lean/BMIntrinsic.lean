import BMObstruct
import BMLocate
/-!
Intrinsic order theorem and descent to an arbitrary smaller standard
target, with no standardness assumption on the source.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s : Nat} {P Q : Table h}

theorem Diff.notBelow (d : Diff Q P P.n r) (o : P.Ordinary) (g : Q.Good) :
    ¬ P.expand Q.n ≺ₗ Q := by
  have hp := d.live
  have hq : 0 < Q.n := Nat.lt_of_lt_of_le d.pos d.left
  intro l
  have le : Q.n ≤ (P.expand Q.n).n := by
    rw [hp.expand_n]
    have z := Nat.mul_le_mul_left Q.n hp.wpos
    rw [Nat.mul_one] at z
    omega
  obtain ⟨x,s,e⟩ : ∃ x s, Diff (P.expand Q.n) Q x s := ⟨_,_,l.difference le⟩
  rcases Nat.lt_trichotomy x P.n with h|h|h
  · have f := e.lt
    rw [expand_old h,d.cols x h] at f
    omega
  · subst x; exact d.gap o g e hq
  exact hp.noLater o g e h

variable [R : Rank h]

include R in
theorem Ordinary.reaches_good (o : P.Ordinary) (g : Q.Good) (e : ¬ P ≺ₗ Q) :
    Desc P Q := by
  induction P using (Below.wellFounded h).induction with
  | h P ih =>
    rcases (lex_total P Q).resolve_left e with f|f
    · subst P; exact .refl _
    rcases f with ⟨_,p⟩ | ⟨i,r,d⟩
    · exact p.desc
    have eq : (P.take i).n = i := Nat.min_eq_left d.right
    have dd : Diff Q (P.take i) (P.take i).n r := by
      rw [eq]
      exact d.rightPre (P.take_pre _) (Nat.le_of_eq eq.symm)
    have ht := expand_step dd.live.npos Q.n
    have ds := (P.desc_take i).last ht
    have lt := ht.below.thenWeak (P.desc_take i).weak
    exact ds.trans (ih _ lt (o.desc ds) (dd.notBelow (o.take _) g))

include R in
theorem Ordinary.reaches (o : P.Ordinary) (s : Q.Standard) (e : ¬ P ≺ₗ Q) :
    Desc P Q := o.reaches_good s.good e

include R in
theorem Good.standard (o : P.Good) : P.Standard :=
  ⟨P.n,(diag_ordinary _ _).reaches_good o (lex_diag_max _ (Nat.le_refl _))⟩

include R in
theorem intrinsic : P.Standard ↔ P.Good := ⟨Standard.good,Good.standard⟩

include R in
theorem Ordinary.go (o : P.Ordinary) (s : Q.Standard) (l : Q ≺ₗ P)
    (k : Nat) (hk : Q.n ≤ k) : Desc (P.expand k) Q :=
  (o.expand _).reaches s ((o.reaches s l.asymm).term (Ne.symm l.ne) hk)

end BM.Table
