import BMTurn
/-!
The computational modules do not import Mathlib. This interface isolates
the only properties of ordinal ranks they use. BMAcc constructs it from
the actual step relation by finite reflection, without extra axioms.
-/
namespace BM
set_option autoImplicit false
namespace Table

class Rank (h : Nat) where
  lt : Table h → Table h → Prop
  wf : WellFounded lt
  trans : ∀ {A B C}, lt A B → lt B C → lt A C
  negTrans : ∀ {A B C}, ¬lt B A → ¬lt C B → ¬lt C A
  step : ∀ {A B}, Step A B → lt A B
  cofinal : ∀ {A B}, lt A B → ∃ C, Step C B ∧ ¬lt C A

variable {h : Nat} {A B C D P : Table h} {i j k : Nat}

inductive Desc : Table h → Table h → Prop
| refl (P : Table h) : Desc P P
| cons {A B C : Table h} : Step B A → Desc B C → Desc A C

theorem Desc.trans (ab : Desc A B) (bc : Desc B C) : Desc A C := by
  induction ab with
  | refl => exact bc
  | cons s _ ih => exact .cons s (ih bc)

theorem Step.desc (s : Step B A) : Desc A B := .cons s (.refl _)

theorem Desc.last (d : Desc A B) (s : Step C B) : Desc A C := d.trans s.desc

theorem Desc.tail (d : Desc A B) : A = B ∨ ∃ C, Desc A C ∧ Step B C := by
  induction d with
  | refl => exact Or.inl rfl
  | @cons A C B s _ ih =>
    right
    rcases ih with rfl | ⟨D,h₁,h₂⟩
    · exact ⟨A,.refl _,s⟩
    exact ⟨D,.cons s h₁,h₂⟩

theorem desc_take (P : Table h) (i : Nat) : Desc P (P.take i) := by
  induction n : P.n using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases hl : P.n ≤ i
    · rw [P.take_all hl]; exact .refl _
    have hn : 0 < P.n := by omega
    have d := ih P.drop.n (by rw [drop_n]; omega) P.drop rfl
    rw [drop, take_take, Nat.min_eq_right (by omega)] at d
    exact .cons (drop_step hn) d

theorem Pre.desc (p : Pre A B) : Desc B A := p.take_eq ▸ (B.desc_take A.n)

theorem expand_desc (hn : 0 < P.n) (k : Nat) : Desc P (P.expand k) :=
  (expand_step hn k).desc

theorem Live.lower_desc (hl : P.Live) : Desc P P.lower :=
  .cons (expand_step hl.npos 1) (desc_take _ _)

theorem expand_desc_expand (P : Table h) (hjk : j ≤ k) : Desc (P.expand k) (P.expand j) :=
  (P.expand_pre hjk).desc

def Standard (P : Table h) : Prop := ∃ n, Desc (diag h n) P

theorem diag_standard (h n : Nat) : Standard (diag h n) := ⟨n,.refl _⟩

theorem Standard.desc (hs : A.Standard) (d : Desc A B) : B.Standard := by
  obtain ⟨n,ha⟩ := hs
  exact ⟨n,ha.trans d⟩

theorem Standard.take (hs : A.Standard) (i : Nat) : (A.take i).Standard :=
  hs.desc (A.desc_take i)

theorem Standard.expand (hs : A.Standard) (hn : 0 < A.n) (k : Nat) :
    (A.expand k).Standard := hs.desc (expand_desc hn k)

theorem Standard.lower (hs : A.Standard) (hl : A.Live) : A.lower.Standard :=
  hs.desc hl.lower_desc

section RankLaws
variable [R : Rank h]

def Below (A B : Table h) : Prop := Rank.lt A B
def Weak (A B : Table h) : Prop := ¬Below B A
def Equal (A B : Table h) : Prop := Weak A B ∧ Weak B A

infix:50 " ≺ʳ " => BM.Table.Below
infix:50 " ≼ʳ " => BM.Table.Weak
infix:50 " ≈ʳ " => BM.Table.Equal

theorem Below.wellFounded (h : Nat) [Rank h] : WellFounded (@Below h _) := Rank.wf

theorem Below.trans (x : A ≺ʳ B) (y : B ≺ʳ C) : A ≺ʳ C := Rank.trans x y

theorem Below.ne_self (A : Table h) : ¬A ≺ʳ A := by
  induction A using (Below.wellFounded h).induction with
  | h A ih =>
    intro e
    exact ih A e e

theorem Weak.refl (A : Table h) : A ≼ʳ A := Below.ne_self A

theorem Weak.trans (x : A ≼ʳ B) (y : B ≼ʳ C) : A ≼ʳ C := Rank.negTrans x y

theorem Below.weak (x : A ≺ʳ B) : A ≼ʳ B := fun e => Below.ne_self A (x.trans e)

theorem Below.ofNot (x : ¬B ≼ʳ A) : A ≺ʳ B := Classical.byContradiction x

theorem Below.thenWeak (x : A ≺ʳ B) (y : B ≼ʳ C) : A ≺ʳ C :=
  .ofNot fun e => y.trans e x

theorem Weak.thenBelow (x : A ≼ʳ B) (y : B ≺ʳ C) : A ≺ʳ C :=
  .ofNot fun e => e.trans x y

theorem Equal.refl (P : Table h) : P ≈ʳ P := ⟨.refl _,.refl _⟩

theorem Equal.symm (e : A ≈ʳ B) : B ≈ʳ A := ⟨e.2,e.1⟩

theorem Equal.trans (x : A ≈ʳ B) (y : B ≈ʳ C) : A ≈ʳ C :=
  ⟨x.1.trans y.1, y.2.trans x.2⟩

theorem Step.below (s : Step A B) : A ≺ʳ B := Rank.step s

theorem expand_below (hn : 0 < P.n) (k : Nat) : P.expand k ≺ʳ P :=
  (expand_step hn k).below

theorem Desc.weak (d : Desc A B) : B ≼ʳ A := by
  induction d with
  | refl => exact .refl _
  | cons a _ ih => exact ih.trans a.below.weak

theorem Live.lower_below (hl : P.Live) : P.lower ≺ʳ P :=
  (hl.lower_pre (k := 1) (by omega)).desc.weak.thenBelow (expand_below hl.npos 1)

theorem Desc.strict (d : Desc A B) (hne : A ≠ B) : B ≺ʳ A := by
  cases d with
  | refl => contradiction
  | cons a b => exact b.weak.thenBelow a.below

theorem Desc.antisymm (d : Desc A B) (le : A ≼ʳ B) : A = B :=
  Classical.byContradiction fun ne => le (d.strict ne)

theorem Below.term (l : A ≺ʳ B) : 0 < B.n ∧ ∃ k, A ≼ʳ B.expand k := by
  obtain ⟨C,⟨hC, k, rfl⟩,h⟩ := Rank.cofinal l
  exact ⟨hC,k,h⟩

theorem Weak.of_terms (s : ∀ k, 0 < A.n → A.expand k ≺ʳ B) : A ≼ʳ B := by
  intro h
  obtain ⟨hn,k,hk⟩ := Below.term h
  exact hk (s k hn)

theorem Weak.of_live_terms (_hl : A.Live) (s : ∀ k, 0 < k → A.expand k ≺ʳ B) : A ≼ʳ B := by
  apply Weak.of_terms
  intro k _
  exact (A.expand_desc_expand (Nat.le_succ k)).weak.thenBelow (s _ (Nat.succ_pos k))

theorem Below.reachable (l : A ≺ʳ B) : ∃ C, Desc B C ∧ A ≈ʳ C := by
  induction B using (Below.wellFounded h).induction with
  | h B ih =>
    obtain ⟨hn,k,hk⟩ := l.term
    by_cases e : B.expand k ≼ʳ A
    · exact ⟨_, expand_desc hn k, hk,e⟩
    obtain ⟨C,d,hc⟩ := ih _ (expand_below hn k) (.ofNot e)
    exact ⟨C,.cons (expand_step hn k) d,hc⟩

theorem Weak.reachable (l : A ≼ʳ B) : ∃ C, Desc B C ∧ A ≈ʳ C := by
  by_cases e : B ≼ʳ A
  · exact ⟨_, .refl _, l, e⟩
  exact Below.reachable (.ofNot e)

/- All descendants of any one source are linearly ordered by actual descent. -/
include R in
theorem Desc.compare (a : Desc P A) (b : Desc P B) : Desc A B ∨ Desc B A := by
  induction P using (Below.wellFounded h).induction with
  | h P ih =>
    cases a with
    | refl => exact .inl b
    | cons x y =>
      cases b with
      | refl => exact .inr (.cons x y)
      | cons z w =>
        obtain ⟨hn,j,rfl⟩ := x
        obtain ⟨_,k,rfl⟩ := z
        rcases Nat.le_total j k with hjk | hkj
        · exact ih _ (expand_below hn k) ((P.expand_desc_expand hjk).trans y) w
        · exact ih _ (expand_below hn j) y ((P.expand_desc_expand hkj).trans w)

include R in
theorem Standard.compare (a : Standard A) (b : Standard B) : Desc A B ∨ Desc B A := by
  obtain ⟨j,hj⟩ := a
  obtain ⟨k,hk⟩ := b
  rcases Nat.le_total j k with hjk | hkj
  · have d := (diag h k).desc_take j
    rw [diag_take, Nat.min_eq_left hjk] at d
    exact (d.trans hj).compare hk
  · have d := (diag h j).desc_take k
    rw [diag_take, Nat.min_eq_left hkj] at d
    exact hj.compare (d.trans hk)

theorem Standard.unique (a : Standard A) (b : Standard B) (e : A ≈ʳ B) : A = B := by
  rcases a.compare b with ab | ba
  · exact ab.antisymm e.1
  exact (ba.antisymm e.2).symm

theorem Standard.desc_iff (a : Standard A) (b : Standard B) : Desc A B ↔ B ≼ʳ A := by
  refine ⟨Desc.weak, fun e => ?_⟩
  rcases a.compare b with ab | ba
  · exact ab
  rw [ba.antisymm e]
  exact .refl _

end RankLaws
end Table
end BM
