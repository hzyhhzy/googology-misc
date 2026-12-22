import HardyGM.Twins

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

namespace Signatures
variable {U : Layers A} (C : Signatures U) {K : ℕ}

/-- The first k levels, written as base-(count+1) digits from high to
    low significance. The base may decrease along a branch. -/
def block : ℕ → A → ℕ
  | 0, _ => 0
  | k+1, x => block k x*(C.count x+1)+C.digit k x

theorem block_bound (k : ℕ) (x : A) : C.block k x < (C.count x+1)^k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have b := Nat.mul_le_mul_right (C.count x+1) (show C.block k x+1 ≤ _ from ih)
    rw [Nat.add_mul,one_mul] at b
    rw [block,Nat.pow_succ]
    have h := C.digit_le k x
    omega

theorem block_mono (e : C.edge x y) (k : ℕ) :
    C.block k y ≤ C.block k x ∧ (U.level x < k → C.block k y < C.block k x) := by
  induction k with
  | zero => exact ⟨le_rfl,by omega⟩
  | succ k ih =>
    have s := C.count_sub e
    rw [block,block]
    rcases le_or_gt k (U.level x) with l|l
    · have u := Nat.mul_le_mul ih.1 (Nat.add_le_add_right s 1)
      refine ⟨Nat.add_le_add u (C.digit_mono e l),fun v => ?_⟩
      have w := C.digit_lt e
      rw [show U.level x = k by omega] at w
      omega
    have t := Nat.mul_le_mul (show C.block k y+1 ≤ _ from ih.2 l) (Nat.add_le_add_right s 1)
    have a := C.digit_le k y
    rw [Nat.add_mul,one_mul] at t
    omega

/-- For each node, replace it by the last copy of its signature in its
    current stratum before taking children. -/
def trim (h : ∀ x, U.level x ≤ K) : Layers A where
  level := U.level
  size := C.block (K+1)
  edge := C.edge
  drop := fun {x _y} e => (C.block_mono e _).2 (Nat.lt_succ_of_le (h x))

theorem path (h : ∀ x, U.level x ≤ K)
    (p : (C.trim h).Path r x y) (l : r ≤ U.level x) : U.Path r x y := by
  induction p with
  | one e => exact C.expand e l
  | more e t _ ih => exact (C.expand e l).trans t (ih t)

theorem gap (h : ∀ x, U.level x ≤ K) (w : U.gap R) : (C.trim h).gap R :=
  fun p a b => w (C.path h p le_rfl) a b

theorem closed (h : ∀ x, U.level x ≤ K) (w : U.Closed D) : (C.trim h).Closed D :=
  fun _ _ _ a e => w.path a (C.expand e (Nat.zero_le _))

theorem rep_on (w : U.Closed D) (a : D.on s x) : D.on s (C.rep x) := by
  rcases (C.twin x).path with l|l
  · rw [← l];exact a
  exact w.path a l

theorem rep_size (k : ℕ) (x : A) : C.block k (C.rep x) ≤ C.block k x := by
  have w := C.twin x
  have sub : C.allowed (C.rep x) ⊆ C.allowed x := by
    rcases w.path with l|l
    · rw [← l]
    exact C.path_sub l
  have a := Set.ncard_le_ncard sub (C.finite _)
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have d : C.available k (C.rep x) ⊆ C.available k x := by
      rintro _ ⟨l,y,e,h,p⟩
      refine ⟨l.trans w.level.le,y,e,h,?_⟩
      rcases w.path with t|t
      · rwa [t]
      have z := t.mono (l.trans w.level.le)
      rcases p with i|q
      · rw [← i]
        exact .inr z
      exact .inr (z.trans l q)
    exact Nat.add_le_add (Nat.mul_le_mul ih (Nat.succ_le_succ a))
      (Set.ncard_le_ncard d ((C.finite _).subset (C.bounded _ _)))

end Signatures

#print axioms Signatures.block_bound
#print axioms Signatures.trim
#print axioms Signatures.gap
#print axioms Signatures.rep_size

end
end SCG.Hardy
