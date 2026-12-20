import BMCode
namespace BM.Table
set_option autoImplicit false
variable {h n i j k r s : Nat} {P Q A B C : Table h}

theorem Live.term_diff (hl : P.Live) (hk : 0 < k) : Diff (P.expand k) P P.n P.top := by
  have h1 := Nat.mul_le_mul_right P.w hk
  rw [Nat.one_mul] at h1
  have := hl.wpos
  refine ⟨hl.npos,by rw [hl.expand_n]; omega,Nat.le_refl _,
    fun _ hi => expand_old hi k,fun t ht => ?_,?_⟩
  · rw [hl.expand_seam hk,seam,if_pos ht]
  rw [hl.expand_seam hk,seam,if_neg (Nat.lt_irrefl _)]
  exact Nat.lt_of_lt_of_eq (P.lt hl.pos _) hl.root_eq

theorem Live.lower_diff (hl : P.Live) : Diff P.lower P P.n P.top :=
  (hl.term_diff (k := 1) (by omega)).leftPre ((P.expand 1).take_pre _) (by
    change P.n ≤ P.lower.n; rw [hl.lower_n]; omega)

theorem drop_lex (hp : 0 < P.n) : P.drop ≺ₗ P :=
  .inl ⟨by rw [drop_n]; omega, P.take_pre _⟩

theorem Step.lex (s : Step A B) : A ≺ₗ B := by
  obtain ⟨hp,k,rfl⟩ := s
  by_cases hk : k = 0
  · rw [hk,expand_zero]; exact drop_lex hp
  by_cases hl : B.Live
  · exact (hl.term_diff (Nat.pos_of_ne_zero hk)).lex
  rw [inert hl]
  exact drop_lex hp

theorem Desc.noLess (d : Desc A B) : ¬A ≺ₗ B := by
  induction d with
  | refl => exact Lex.irrefl _
  | cons s d ih => exact fun l => ih (s.lex.trans l)

theorem Desc.lex (d : Desc A B) (hne : A ≠ B) : B ≺ₗ A :=
  ((lex_total A B).resolve_left d.noLess).resolve_left hne

theorem Pre.noLess (a : Pre A B) : ¬B ≺ₗ A := a.desc.noLess

theorem Pre.n_lt (a : Pre A B) (ne : A ≠ B) : A.n < B.n := by
  rcases Nat.eq_or_lt_of_le a.le with e | e
  · exact False.elim (ne (Pre.unique B a (Pre.refl _) e))
  exact e

theorem Lex.pre_right (l : A ≺ₗ B) (p : Pre B C) : A ≺ₗ C := by
  by_cases e : B = C
  · rw [e] at l; exact l
  exact l.trans (.inl ⟨p.n_lt e,p⟩)

theorem Lex.pre_left (l : B ≺ₗ C) (p : Pre A B) : A ≺ₗ C := by
  by_cases e : A = B
  · rw [e]; exact l
  exact Lex.trans (.inl ⟨p.n_lt e,p⟩) l

theorem Lex.difference (l : P ≺ₗ Q) (hn : Q.n ≤ P.n) :
    Diff P Q (P.mismatch Q) (P.mismatchRow Q (P.mismatch Q)) := by
  have e : P.mismatch Q ≠ 0 := by
    intro eq
    rw [mismatch_symm] at eq
    exact (mismatch_pre eq hn).noLess l
  exact (mismatch_diff e).resolve_right fun d => l.asymm d.lex

/-- A shorter prefix may not witness a strict discrepancy if it is a
prefix of the target. Taking at least its entire width avoids that. -/
theorem Pre.lex_reflect (p : Pre A B) (hn : C.n ≤ A.n) (l : A ≺ₗ C) : B ≺ₗ C :=
  ((l.difference hn).leftExt p).lex

theorem lex_diag_max (P : Table h) (hn : P.n ≤ n) : ¬diag h n ≺ₗ P := by
  intro l
  have d := l.difference (by rw [diag_n];exact hn)
  have b := d.left
  rw [diag_n] at b
  have lo := d.lt
  rw [diag_p b d.rle] at lo
  have := P.lt d.pos (diag h n |>.mismatchRow P ((diag h n).mismatch P))
  omega

theorem Diff.first_col (d : Diff P Q i r) : P.mismatch Q = i := by
  have neq : P.mismatchRow Q i ≠ 0 := fun e => by
    have a := d.lt
    rw [mismatchRow_eq e r] at a; omega
  apply first.eq d.pos (Nat.le_min.mpr ⟨d.left,d.right⟩) (by simpa)
  intro j _ hj
  simp [mismatchRow,d.cols _ hj]
  exact Classical.byContradiction (fun ne => Bool.false_ne_true (first.hit ne))

theorem Diff.first_row (d : Diff P Q i r) : P.mismatchRow Q i = r := by
  apply first.eq d.rpos d.rle (by simpa using Nat.ne_of_lt d.lt)
  intro j _ hj
  simp [d.rows _ hj]

theorem Step.monotone_lex (s : Step A P) (l : ¬A ≺ₗ B) (hn : B.n ≤ n) :
    ¬P.expand n ≺ₗ B := by
  obtain ⟨hp,k,rfl⟩ := s
  intro e
  rcases Nat.le_total k n with q | q
  · exact l (e.pre_left (P.expand_pre q))
  by_cases hl : P.Live
  · have hle : B.n ≤ (P.expand n).n := by
      have hm := Nat.mul_le_mul_left n hl.wpos
      rw [Nat.mul_one] at hm
      rw [hl.expand_n]; omega
    exact l ((P.expand_pre q).lex_reflect hle e)
  rw [inert hl] at e l
  exact l e

/-- A real strict target reachable from P is below term n as soon as
the target itself has at most n columns. -/
theorem Desc.term (d : Desc P B) (ne : P ≠ B) (hn : B.n ≤ n) : ¬P.expand n ≺ₗ B := by
  cases d with
  | refl => contradiction
  | cons s t => exact s.monotone_lex t.noLess hn

variable [R : Rank h]

include R in
theorem Standard.desc_of_not_lt (a : Standard A) (b : Standard B) (l : ¬A ≺ₗ B) :
    Desc A B := by
  rcases a.compare b with ab | ba
  · exact ab
  by_cases e : B = A
  · rw [e]; exact .refl _
  exact False.elim (l (ba.lex e))

theorem Standard.rank_iff (a : Standard A) (b : Standard B) :
    A ≺ₗ B ↔ A ≺ʳ B := by
  constructor
  · intro l
    exact (b.desc_of_not_lt a l.asymm).strict (Ne.symm l.ne)
  intro r
  rcases lex_total A B with l | l | l
  · exact l
  · rw [l] at r; exact False.elim (Below.ne_self _ r)
  exact False.elim ((a.desc_of_not_lt b l.asymm).weak r)

include R in
theorem Standard.from_diag (hs : P.Standard) (hn : P.n ≤ n) : Desc (diag h n) P :=
  (diag_standard _ _).desc_of_not_lt hs (lex_diag_max _ hn)

end BM.Table
