import BMCopy
/-!
Lexicographic order of absolute parent columns. A proper prefix is smaller.
The first mismatch is found by two bounded scans.
-/
namespace BM

set_option autoImplicit false

/-- First positive index ≤ n satisfying the test, with 0 as the sentinel. -/
def first (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => let i := first f n
           if i ≠ 0 then i else if f (n+1) then n+1 else 0

namespace first
variable {f : Nat → Bool} {n i : Nat}

theorem spec (f : Nat → Bool) (n : Nat) :
    first f n ≤ n ∧ (first f n ≠ 0 → f (first f n) = true) ∧
    ∀ i, 0 < i → i ≤ n → f i = true → first f n ≠ 0 ∧ first f n ≤ i := by
  induction n with
  | zero => simp [first]; omega
  | succ n ih =>
    rw [first]
    by_cases e : first f n = 0
    · rw [if_neg (by omega)]
      by_cases b : f (n+1) = true
      · rw [if_pos b]
        refine ⟨Nat.le_refl _,fun _ => b,fun i hi hu bi => ?_⟩
        by_cases h : i ≤ n
        · exact False.elim ((ih.2.2 i hi h bi).1 e)
        omega
      rw [if_neg b]
      refine ⟨Nat.zero_le _,fun h => False.elim (h rfl),fun i hi hu bi => ?_⟩
      have ne : i ≠ n+1 := by rintro rfl; contradiction
      exact False.elim ((ih.2.2 i hi (by omega) bi).1 e)
    rw [if_pos e]
    refine ⟨by omega,ih.2.1,fun i hi hu bi => ?_⟩
    by_cases h : i ≤ n
    · exact ih.2.2 i hi h bi
    omega

theorem le (f : Nat → Bool) (n : Nat) : first f n ≤ n := (spec f n).1

theorem hit (e : first f n ≠ 0) : f (first f n) = true := (spec f n).2.1 e

theorem earlier (hi : 0 < i) (hx : i < first f n) : f i ≠ true :=
  fun e => Nat.not_le_of_lt hx ((spec f n).2.2 i hi (by have := le f n; omega) e).2

theorem none (e : first f n = 0) (hi : 0 < i) (hu : i ≤ n) : f i ≠ true :=
  fun b => ((spec f n).2.2 i hi hu b).1 e

theorem eq (hi : 0 < i) (hu : i ≤ n) (hf : f i = true)
    (hx : ∀ j, 0 < j → j < i → f j ≠ true) : first f n = i := by
  obtain ⟨hn,hb⟩ := (spec f n).2.2 i hi hu hf
  rcases Nat.eq_or_lt_of_le hb with he | he
  · exact he
  exact False.elim (hx _ (by omega) he (hit hn))

end first
namespace Table
variable {h i j k x y z t r s : Nat} {P Q A B C : Table h}

/-- First strict coordinate. Both tables have a real column at i. -/
structure Diff (P Q : Table h) (i r : Nat) : Prop where
  pos : 0 < i
  left : i ≤ P.n
  right : i ≤ Q.n
  cols : ∀ j, j < i → ∀ s, P.p j s = Q.p j s
  rows : ∀ s, s < r → P.p i s = Q.p i s
  lt : P.p i r < Q.p i r

def Lex (P Q : Table h) := (P.n < Q.n ∧ Pre P Q) ∨ ∃ i r, Diff P Q i r

infix:50 " ≺ₗ " => BM.Table.Lex

theorem Diff.rpos (d : Diff P Q i r) : 0 < r := by
  have := d.lt
  by_cases e : r = 0
  · simp [e] at this
  omega

theorem Diff.rle (d : Diff P Q i r) : r ≤ h :=
  (Q.bound d.rpos (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) d.lt))).2.1

theorem Diff.lex (d : Diff P Q i r) : P ≺ₗ Q := .inr ⟨_,_,d⟩

theorem Diff.leftPre (d : Diff P Q i r) (a : Pre A P) (hi : i ≤ A.n) : Diff A Q i r :=
  ⟨d.pos,hi,d.right,fun j hj s => (a.eq (by omega : j ≤ A.n) s).trans (d.cols _ hj s),
    fun s hs => (a.eq hi s).trans (d.rows s hs),by rw [a.eq hi]; exact d.lt⟩

theorem Diff.rightPre (d : Diff P Q i r) (b : Pre B Q) (hi : i ≤ B.n) : Diff P B i r :=
  ⟨d.pos,d.left,hi,fun j hj s => (d.cols _ hj s).trans (b.eq (by omega : j ≤ B.n) s).symm,
    fun s hs => (d.rows s hs).trans (b.eq hi s).symm,by rw [b.eq hi]; exact d.lt⟩

theorem Diff.leftExt (d : Diff P Q i r) (a : Pre P A) : Diff A Q i r :=
  ⟨d.pos,Nat.le_trans d.left a.le,d.right,
    fun j hj s => (a.eq (Nat.le_trans (Nat.le_of_lt hj) d.left) s).symm.trans (d.cols _ hj s),
    fun s hs => (a.eq d.left s).symm.trans (d.rows s hs),by rw [← a.eq d.left]; exact d.lt⟩

theorem Diff.rightExt (d : Diff P Q i r) (b : Pre Q B) : Diff P B i r :=
  ⟨d.pos,d.left,Nat.le_trans d.right b.le,
    fun j hj s => (d.cols _ hj s).trans (b.eq (Nat.le_trans (Nat.le_of_lt hj) d.right) s),
    fun s hs => (d.rows s hs).trans (b.eq d.right s),by rw [← b.eq d.right]; exact d.lt⟩

theorem Diff.earlier (d : Diff A B i r) (e : Diff B C j s) (hij : i < j) :
    Diff A C i r :=
  ⟨d.pos,d.left,Nat.le_trans (Nat.le_of_lt hij) e.right,
    fun x hx t => (d.cols _ hx t).trans (e.cols x (by omega) t),
    fun t ht => (d.rows t ht).trans (e.cols _ hij t),by rw [← e.cols _ hij]; exact d.lt⟩

theorem Diff.later (d : Diff A B i r) (e : Diff B C j s) (hij : j < i) :
    Diff A C j s :=
  ⟨e.pos,Nat.le_trans (Nat.le_of_lt hij) d.left,e.right,
    fun x hx t => (d.cols _ (by omega : x < i) t).trans (e.cols x hx t),
    fun t ht => (d.cols _ hij t).trans (e.rows t ht),by rw [d.cols _ hij]; exact e.lt⟩

theorem Diff.aligned (d : Diff A B i r) (e : Diff B C i s) : Diff A C i (min r s) := by
  refine ⟨d.pos,d.left,e.right,fun x hx t => (d.cols x hx t).trans (e.cols x hx t),
    fun t ht => (d.rows t (by omega)).trans (e.rows t (by omega)),?_⟩
  rcases Nat.lt_trichotomy r s with h1 | h1 | h1
  · rw [Nat.min_eq_left (Nat.le_of_lt h1), ← e.rows _ h1]; exact d.lt
  · subst s; rw [Nat.min_self]; exact Nat.lt_trans d.lt e.lt
  rw [Nat.min_eq_right (Nat.le_of_lt h1),d.rows _ h1]; exact e.lt

theorem Lex.trans (d : A ≺ₗ B) (e : B ≺ₗ C) : A ≺ₗ C := by
  rcases d with ⟨hn,p⟩ | ⟨i,r,d⟩
  · rcases e with ⟨hm,q⟩ | ⟨i,r,e⟩
    · exact .inl ⟨Nat.lt_trans hn hm,p.trans q⟩
    by_cases h : i ≤ A.n
    · exact (e.leftPre p h).lex
    have := e.right
    exact .inl ⟨by omega, by exact ⟨by omega,fun hj s =>
      (p.eq hj s).trans (e.cols _ (by omega) s)⟩⟩
  rcases e with ⟨_,q⟩ | ⟨j,s,e⟩
  · exact (d.rightExt q).lex
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (d.earlier e h).lex
  · subst j; exact (d.aligned e).lex
  exact (d.later e h).lex

theorem Lex.irrefl (A : Table h) : ¬ A ≺ₗ A := by
  rintro (⟨a,_⟩ | ⟨_,_,d⟩)
  · omega
  exact Nat.lt_irrefl _ d.lt

theorem Lex.asymm (d : A ≺ₗ B) : ¬B ≺ₗ A := fun e => Lex.irrefl _ (d.trans e)
theorem Lex.ne (d : A ≺ₗ B) : A ≠ B := by rintro rfl; exact Lex.irrefl _ d

/-- Find the first row and column where both arrays still have entries. -/
def mismatchRow (P Q : Table h) (i : Nat) := first (fun r => P.p i r != Q.p i r) h

def mismatch (P Q : Table h) :=
  first (fun i => P.mismatchRow Q i != 0) (min P.n Q.n)

theorem mismatchRow_eq (e : P.mismatchRow Q i = 0) (r : Nat) : P.p i r = Q.p i r := by
  by_cases h0 : r = 0
  · simp [h0]
  by_cases hh : h < r
  · rw [P.above hh,Q.above hh]
  have x := first.none e (by omega : 0 < r) (by omega)
  simpa using x

theorem mismatch_eq (e : P.mismatch Q = 0) (hi : i ≤ P.n) (hj : i ≤ Q.n)
    (r : Nat) : P.p i r = Q.p i r := by
  by_cases h0 : i = 0
  · simp [h0]
  have x := first.none e (by omega : 0 < i) (by omega)
  exact mismatchRow_eq (by simpa using x) r

theorem mismatch_pre (e : P.mismatch Q = 0) (hn : P.n ≤ Q.n) : Pre P Q :=
  ⟨hn,fun hi => mismatch_eq e hi (Nat.le_trans hi hn)⟩

theorem mismatch_symm (P Q : Table h) : P.mismatch Q = Q.mismatch P := by
  have c : ∀ i, P.mismatchRow Q i = Q.mismatchRow P i := by
    intro i
    unfold mismatchRow
    congr 1
    funext r
    simp [bne_comm]
  simp only [mismatch,c,Nat.min_comm]

theorem mismatch_diff (hx : P.mismatch Q ≠ 0) :
    let i := P.mismatch Q
    let r := P.mismatchRow Q i
    Diff P Q i r ∨ Diff Q P i r := by
  let i := P.mismatch Q
  let r := P.mismatchRow Q i
  have hu : i ≤ min P.n Q.n := first.le _ _
  have hy : P.mismatchRow Q i ≠ 0 := by simpa [i,mismatch] using first.hit hx
  have hz : P.p i r ≠ Q.p i r := by simpa [r,mismatchRow] using first.hit hy
  have cols : ∀ j, j < i → ∀ s, P.p j s = Q.p j s := by
    intro j hj s
    by_cases e : j = 0
    · simp [e]
    have u := first.earlier (by omega : 0 < j) (show j < P.mismatch Q from hj)
    exact mismatchRow_eq (by simpa using u) s
  have rows : ∀ s, s < r → P.p i s = Q.p i s := by
    intro s hs
    by_cases e : s = 0
    · simp [e]
    have u := first.earlier (by omega : 0 < s) (show s < P.mismatchRow Q i from hs)
    simpa using u
  have hi : 0 < i := Nat.pos_of_ne_zero hx
  rcases Nat.lt_or_gt_of_ne hz with hl | hl
  · exact .inl ⟨hi,by omega,by omega,cols,rows,hl⟩
  exact .inr ⟨hi,by omega,by omega,fun j hj s => (cols j hj s).symm,
    fun s hs => (rows s hs).symm,hl⟩

theorem lex_total (P Q : Table h) : P ≺ₗ Q ∨ P = Q ∨ Q ≺ₗ P := by
  by_cases e : P.mismatch Q = 0
  · rcases Nat.lt_trichotomy P.n Q.n with h|h|h
    · exact .inl (.inl ⟨h,mismatch_pre e (by omega)⟩)
    · exact .inr (.inl (Table.ext h fun _ _ hi _ _ _ => mismatch_eq e hi (by omega) _))
    rw [mismatch_symm] at e
    exact .inr (.inr (.inl ⟨h,mismatch_pre e (by omega)⟩))
  rcases mismatch_diff e with d|d
  · exact .inl d.lex
  exact .inr (.inr d.lex)

instance : Decidable (P ≺ₗ Q) :=
  decidable_of_iff
    (if P.mismatch Q = 0 then P.n < Q.n else
      let i := P.mismatch Q
      let r := P.mismatchRow Q i
      P.p i r < Q.p i r) (by
      by_cases e : P.mismatch Q = 0
      · rw [if_pos e]
        refine ⟨fun l => .inl ⟨l,mismatch_pre e (Nat.le_of_lt l)⟩,fun l => ?_⟩
        rcases l with ⟨a,_⟩ | ⟨i,r,d⟩
        · exact a
        have := d.lt
        rw [mismatch_eq e d.left d.right] at this
        omega
      rw [if_neg e]
      rcases mismatch_diff e with d|d
      · exact ⟨fun _ => d.lex,fun _ => d.lt⟩
      exact ⟨fun l => False.elim (Nat.lt_asymm l d.lt),fun l => False.elim (l.asymm d.lex)⟩)

end Table
end BM
