import BMLex
/-!
A bounded integer rank for the finite lex order. This rank is distinct
from the ordinal expansion rank. It is only used for terminating the two
finite scans, one decreasing and one increasing in the lex order.
-/
namespace BM
set_option autoImplicit false

def pack (b : Nat) (f : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => pack b f n * b + f (n+1)

namespace pack
variable {b n x y i u : Nat} {f g : Nat → Nat}

theorem jump (l : x < y) (h : u < b) : x*b+u < y*b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (x*b)) (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ l)

theorem bound (hf : ∀ i, 0 < i → i ≤ n → f i < b) : pack b f n < b^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.pow_succ]
    exact jump (ih fun i hi hx => hf i hi (by omega)) (hf _ (by omega) (Nat.le_refl _))

theorem congr (b : Nat) (he : ∀ j, 0 < j → j ≤ n → f j = g j) : pack b f n = pack b g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,he _ (by omega) (Nat.le_refl _),ih fun j hj hu => he _ hj (by omega)]

theorem lt (hf : ∀ i, 0 < i → i ≤ n → f i < b) (hi : 0 < i) (hi' : i ≤ n)
    (he : ∀ j, 0 < j → j < i → f j = g j) (hl : f i < g i) :
    pack b f n < pack b g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack,pack]
    by_cases e : i = n+1
    · subst i
      rw [congr (g := g) b (fun j hj hu => he j hj (by omega))]
      exact Nat.add_lt_add_left hl _
    have d := jump (ih (fun j hj hu => hf j hj (by omega)) (by omega))
      (hf (n+1) (by omega) (by omega))
    exact Nat.lt_of_lt_of_le d (Nat.le_add_right _ _)
end pack

namespace Table
variable {h i j r s n : Nat} {P Q : Table h}

def tag (P : Table h) (n i : Nat) : Nat :=
  if i ≤ P.n then pack (n+1) (P.p i) h + 1 else 0

def alphabet (h n : Nat) := (n+1)^h+1

def score (P : Table h) (n : Nat) := pack (alphabet h n) (P.tag n) n

theorem digit_lt (P : Table h) (hi : i ≤ n) (r : Nat) : P.p i r < n+1 :=
  Nat.lt_succ_of_le (Nat.le_trans (P.le _ _) hi)

theorem tag_lt (P : Table h) (hi : i ≤ n) : P.tag n i < alphabet h n := by
  unfold tag alphabet
  split
  · exact Nat.succ_lt_succ (pack.bound (fun r _ _ => P.digit_lt hi r))
  omega

theorem score_lt (P : Table h) (n : Nat) : P.score n < (alphabet h n)^n :=
  pack.bound (fun _ _ hi => P.tag_lt hi)

theorem tag_eq (hi : i ≤ P.n) (hi' : i ≤ Q.n) (he : ∀ r, P.p i r = Q.p i r) :
    P.tag n i = Q.tag n i := by
  rw [tag,tag,if_pos hi,if_pos hi',funext he]

theorem Diff.tag_lt (d : Diff P Q i r) (hi : i ≤ n) : P.tag n i < Q.tag n i := by
  rw [tag,tag,if_pos d.left,if_pos d.right]
  exact Nat.succ_lt_succ (pack.lt (fun j _ _ => P.digit_lt hi j) d.rpos d.rle
    (fun j _ hj => d.rows _ hj) d.lt)

theorem Lex.score (d : P ≺ₗ Q) (hn : Q.n ≤ n) : P.score n < Q.score n := by
  rcases d with ⟨l,p⟩ | ⟨i,r,d⟩
  · refine pack.lt (fun i _ hi => P.tag_lt hi) (Nat.succ_pos P.n) (by omega) ?_ ?_
    · intro j _ hj
      exact tag_eq (by omega) (by omega) (p.eq (by omega))
    · rw [tag,tag,if_neg (by omega : ¬ P.n+1 ≤ P.n),if_pos (by omega : P.n+1 ≤ Q.n)]
      omega
  have hl := d.left
  have hr := d.right
  refine pack.lt (fun i _ hi => P.tag_lt hi) d.pos (by omega) ?_ (d.tag_lt (by omega))
  exact fun j _ hj => tag_eq (by omega) (by omega) (d.cols _ hj)

def budget (P : Table h) (n : Nat) := (alphabet h n)^n - P.score n

theorem Lex.budget (d : P ≺ₗ Q) (hn : Q.n ≤ n) : Q.budget n < P.budget n := by
  unfold Table.budget
  have := d.score hn
  have := Q.score_lt n
  omega

end Table
end BM
