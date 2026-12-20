import RiseCache
/-! The recognizer reads multiplicities by counting equal entries in
the last column. Ordinary legality implies that the entries occur in
nonincreasing order. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


def tally (P : Table h) (f : Nat → Bool) : Nat → Nat
| 0 => 0
| r+1 => tally P f r + if f (P.p P.n (r+1)) then 1 else 0

def count (P : Table h) (a : Nat) := tally P (fun i => i == a) h

def cut (P : Table h) (a : Nat) := tally P (fun i => decide (a ≤ i)) h

theorem cut_add (P : Table h) (a : Nat) : cut P a = cut P (a+1) + count P a := by
  unfold cut count
  suffices z : ∀ n, tally P (fun i => decide (a ≤ i)) n =
      tally P (fun i => decide (a+1 ≤ i)) n + tally P (fun i => i == a) n from z h
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tally,beq_iff_eq,decide_eq_true_eq,ih]
    split <;> split <;> split <;> omega

theorem tally_bound (P : Table h) (f : Nat → Bool) (n : Nat) : tally P f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [tally];split <;> omega

theorem tally_all (mp : P.Marked) (hi : a ≤ P.p P.n i) :
    tally P (fun y => decide (a ≤ y)) i = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [tally,decide_eq_true_eq,if_pos hi]
    rw [ih (Nat.le_trans hi (mp.row_le (Nat.le_refl _) (Nat.le_succ _)))]

theorem tally_order (mp : P.Marked) (hr : 0 < r) (n : Nat) :
    r ≤ tally P (fun y => decide (a ≤ y)) n ↔ r ≤ n ∧ a ≤ P.p P.n r := by
  induction n with
  | zero => simp [tally];omega
  | succ n ih =>
    by_cases f : a ≤ P.p P.n (n+1)
    · rw [tally_all mp f]
      exact ⟨fun e => ⟨e,Nat.le_trans f (mp.row_le (Nat.le_refl _) e)⟩,fun e => e.1⟩
    simp only [tally,decide_eq_true_eq,if_neg f,Nat.add_zero,ih]
    constructor
    · rintro ⟨e,g⟩;exact ⟨by omega,g⟩
    rintro ⟨e,g⟩
    exact ⟨by by_cases b : r=n+1; · subst r;omega
              omega,g⟩

theorem cut_iff (mp : P.Marked) (ha : 0 < a) (hr : 0 < r) :
    r ≤ cut P a ↔ a ≤ P.p P.n r := by
  rw [cut,tally_order mp hr]
  exact ⟨fun e => e.2,fun e => ⟨(P.bound hr (by omega : P.p P.n r ≠ 0)).2.1,e⟩⟩

theorem middle (mp : P.Marked) (ha : 0 < a) (lo : cut P (a+1) < r) (up : r ≤ cut P a) :
    P.p P.n r = a := by
  have h1 := (cut_iff mp ha (by omega : 0 < r)).mp up
  have h2 := cut_iff mp (by omega : 0 < a+1) (by omega : 0 < r)
  omega

theorem cut_last (mp : P.Marked) (hn : 0 < P.n) : cut P P.n = 0 := by
  have h1 := cut_iff mp hn Nat.one_pos
  have h2 := P.lt hn 1
  omega

theorem cut_first (mp : P.Marked) : cut P 1 = P.top := by
  unfold Table.top
  symm
  apply P.control_unique
  · by_cases e : cut P 1 = 0
    · exact .inl e
    exact .inr (Nat.ne_of_gt ((cut_iff mp Nat.one_pos (by omega : 0 < cut P 1)).mp
      (Nat.le_refl _)))
  intro r hr
  have := cut_iff mp Nat.one_pos (by omega : 0 < r);omega

def Remainder (P : Table h) (a : Nat) (T : Tail) :=
  ∀ i, 0 < i → T.get i = P.p P.n (cut P (a+1)+i)

theorem begin_tail (mp : P.Marked) :
    Remainder P 1 (.run 1 (count P 1)) := by
  intro i hi
  rw [Tail.run_get _ _ hi]
  have z := cut_add P 1
  by_cases e : i ≤ count P 1
  · rw [if_pos e]
    exact (middle mp Nat.one_pos (by omega) (by omega)).symm
  rw [if_neg e]
  have := cut_iff mp Nat.one_pos (by omega : 0 < cut P (1+1)+i)
  omega

theorem Remainder.more (w : Remainder P a T) (mp : P.Marked) :
    Remainder P (a+1) (T.push (a+1) (count P (a+1))) := by
  intro i hi
  have z := cut_add P (a+1)
  by_cases e : i ≤ count P (a+1)
  · rw [T.front hi e]
    exact (middle mp (by omega : 0 < a+1) (by omega) (by omega)).symm
  rw [T.back (by omega : count P (a+1) < i),w _ (by omega : 0 < i-count P (a+1))]
  congr 1;omega

end BM.Table.Rise
