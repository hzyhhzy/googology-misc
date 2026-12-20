import Init

/-!
Fixed finite height. Real columns and real rows are numbered from 1.
Zero is an absent edge. Row 0 is an auxiliary predecessor path.
All positive rows vanish outside the rectangle. The type enforces
triangularity but does not require a nearest-smaller or chain condition.
-/

namespace BM
set_option autoImplicit false

structure Table (h : Nat) where
  n : Nat
  p : Nat → Nat → Nat
  base : ∀ i, p i 0 = i - 1
  bound : ∀ {i r}, 0 < r → p i r ≠ 0 → i ≤ n ∧ r ≤ h ∧ p i r < i

namespace Table

attribute [simp] base

variable {h : Nat} (P : Table h) {i j r s u : Nat}

theorem lt (hi : 0 < i) (r : Nat) : P.p i r < i := by
  by_cases hr : r = 0
  · rw [hr, P.base]
    omega
  by_cases hz : P.p i r = 0
  · omega
  exact (P.bound (by omega) hz).2.2

theorem lt_of_ne (hz : P.p i r ≠ 0) : P.p i r < i := by
  by_cases hr : r = 0
  · subst r
    rw [P.base] at hz ⊢
    omega
  exact (P.bound (by omega) hz).2.2

@[simp] theorem zero (r : Nat) : P.p 0 r = 0 := by
  by_cases h0 : P.p 0 r = 0
  · exact h0
  have := P.lt_of_ne h0
  omega

theorem le (i r : Nat) : P.p i r ≤ i := by
  by_cases hi : i = 0
  · simp [hi]
  have := P.lt (by omega : 0 < i) r
  omega

theorem above (hr : h < r) (i : Nat) : P.p i r = 0 := by
  by_cases hz : P.p i r = 0
  · exact hz
  have := P.bound (by omega) hz
  omega

theorem outside (hi : P.n < i) (hr : 0 < r) : P.p i r = 0 := by
  by_cases hz : P.p i r = 0
  · exact hz
  have := P.bound hr hz
  omega

@[ext] theorem ext {A B : Table h} (hn : A.n = B.n)
    (hp : ∀ i, 0 < i → i ≤ A.n → ∀ r, 0 < r → r ≤ h → A.p i r = B.p i r) :
    A = B := by
  have eq : A.p = B.p := by
    funext i r
    by_cases hi : i = 0
    · simp [hi]
    by_cases hr : r = 0
    · simp [hr]
    by_cases hn' : i ≤ A.n
    · by_cases h' : r ≤ h
      · exact hp i (by omega) hn' r (by omega) h'
      rw [A.above (by omega : h < r), B.above (by omega : h < r)]
    rw [A.outside (by omega : A.n < i) (by omega : 0 < r),
      B.outside (by omega : B.n < i) (by omega : 0 < r)]
  cases A
  cases B
  simp only [mk.injEq]
  exact ⟨hn,eq⟩

/-- Store an address formula once. Otherwise a nested chain of generated
turns can repeatedly evaluate the whole preceding table for one cell. -/
private def tabulate (h n : Nat) (f : Nat → Nat → Nat) : Array (Array Nat) :=
  ((List.range n).map fun i => ((List.range h).map fun r => f (i+1) (r+1)).toArray).toArray

private def lookup (a : Array (Array Nat)) (i r : Nat) : Nat :=
  ((a[i-1]?.getD #[])[r-1]?).getD 0

private theorem lookup_tabulate {n : Nat} {f : Nat → Nat → Nat}
    (hi : 0 < i) (hi' : i ≤ n) (hr : 0 < r) (hr' : r ≤ h) :
    lookup (tabulate h n f) i r = f i r := by
  simp [lookup,tabulate,show i-1 < n by omega,show r-1 < h by omega,
    Nat.sub_add_cancel hi,Nat.sub_add_cancel hr]

private def buildCore (h n : Nat) (f : Nat → Nat → Nat) : Table h where
  n := n
  p i r := if r = 0 then i-1 else if i ≤ n ∧ r ≤ h ∧ f i r < i then f i r else 0
  base _ := by simp
  bound := by
    intro i r hr hp
    simp only [if_neg (Nat.ne_of_gt hr)] at hp ⊢
    split at hp
    · rename_i hx
      simp [hx]
    contradiction

/-- Rectangularize an address formula, replacing out-of-bounds edges by 0. -/
def build (h n : Nat) (f : Nat → Nat → Nat) : Table h :=
  buildCore h n (lookup (tabulate h n f))

@[simp] theorem build_n (n : Nat) (f : Nat → Nat → Nat) : (build h n f).n = n := rfl

theorem build_p {n : Nat} {f : Nat → Nat → Nat} (hi : i ≤ n) (hr : 0 < r)
    (hr' : r ≤ h) (hf : f i r < i) : (build h n f).p i r = f i r := by
  simp [build, buildCore, Nat.ne_of_gt hr, hi, hr', lookup_tabulate (by omega : 0 < i) hi hr hr', hf]

def take (j : Nat) : Table h :=
  ⟨min j P.n, fun i r => if r = 0 ∨ i ≤ j then P.p i r else 0, by simp, by
    intro i r hr hp
    split at hp
    · rename_i hc
      have hb := P.bound hr hp
      rw [if_pos hc]
      omega
    contradiction⟩

@[simp] theorem take_n (j : Nat) : (P.take j).n = min j P.n := rfl

theorem take_p (hi : i ≤ j) (r : Nat) : (P.take j).p i r = P.p i r := by
  simp [take, hi]

@[simp] theorem take_all (hi : P.n ≤ i) : P.take i = P := by
  apply Table.ext (by simp [hi])
  intro j _ hj r _ _
  exact P.take_p (by rw [take_n] at hj; omega) _

@[simp] theorem take_take (i j : Nat) : (P.take i).take j = P.take (min i j) := by
  apply Table.ext (by simp only [take_n]; omega)
  intro x _ hx r _ _
  simp only [take_n] at hx
  rw [(P.take i).take_p (by omega : x ≤ j), P.take_p (by omega : x ≤ i),
    P.take_p (by omega : x ≤ min i j)]

def diag (h n : Nat) : Table h := build h n fun i _ => i-1

@[simp] theorem diag_n (h n : Nat) : (diag h n).n = n := rfl

theorem diag_p {n : Nat} (hi : i ≤ n) (hr : r ≤ h) :
    (diag h n).p i r = i-1 := by
  by_cases hi0 : i = 0
  · simp [hi0]
  by_cases hr0 : r = 0
  · simp [hr0]
  exact build_p (f := fun i _ => i-1) hi (by omega) hr (by omega)

@[simp] theorem diag_take (h n i : Nat) : (diag h n).take i = diag h (min i n) := by
  apply Table.ext (by rfl)
  intro x _ hx r _ hr
  change x ≤ min i n at hx
  rw [(diag h n).take_p (by omega : x ≤ i), diag_p (by omega : x ≤ n) hr, diag_p hx hr]

/-- Agreement up to the shorter table, including all rows. -/
structure Pre (A B : Table h) : Prop where
  le : A.n ≤ B.n
  eq : ∀ {i}, i ≤ A.n → ∀ r, A.p i r = B.p i r

theorem Pre.refl : Pre P P := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Pre.trans {A B C : Table h} (h₁ : Pre A B) (h₂ : Pre B C) : Pre A C :=
  ⟨Nat.le_trans h₁.le h₂.le, fun hi r =>
    (h₁.eq hi r).trans (h₂.eq (Nat.le_trans hi h₁.le) r)⟩

theorem Pre.unique {A B : Table h} (ha : Pre A P) (hb : Pre B P) (hn : A.n = B.n) :
    A = B := by
  apply Table.ext hn
  intro x _ hx r _ _
  exact (ha.eq hx r).trans (hb.eq (hn ▸ hx) r).symm

theorem take_pre (i : Nat) : Pre (P.take i) P :=
  ⟨Nat.min_le_right _ _, fun hi => P.take_p (Nat.le_trans hi (Nat.min_le_left _ _))⟩

theorem Pre.take_eq {A B : Table h} (hpre : Pre A B) : B.take A.n = A :=
  Pre.unique B (B.take_pre _) hpre (by simp [hpre.le])

def ctrlUp (i : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => if P.p i (r+1) = 0 then ctrlUp i r else r+1

def control (i : Nat) : Nat := P.ctrlUp i h

private theorem ctrlUp_spec (i t : Nat) :
    P.ctrlUp i t ≤ t ∧
    (P.ctrlUp i t ≠ 0 → P.p i (P.ctrlUp i t) ≠ 0) ∧
    (∀ r, P.ctrlUp i t < r → r ≤ t → P.p i r = 0) := by
  induction t with
  | zero => simp [ctrlUp]; omega
  | succ t ih =>
    rw [ctrlUp]
    split
    · refine ⟨by omega, ih.2.1, ?_⟩
      intro r hr hrt
      by_cases hx : r = t+1
      · subst r; assumption
      exact ih.2.2 r hr (by omega)
    · refine ⟨Nat.le_refl _, fun _ => by assumption, fun _ ha hb => by omega⟩

theorem control_le (i : Nat) : P.control i ≤ h := (P.ctrlUp_spec i h).1

theorem at_control (hp : P.control i ≠ 0) : P.p i (P.control i) ≠ 0 :=
  (P.ctrlUp_spec i h).2.1 hp

theorem above_control (hr : P.control i < r) : P.p i r = 0 := by
  by_cases hh : r ≤ h
  · exact (P.ctrlUp_spec i h).2.2 r hr hh
  exact P.above (by omega) i

theorem control_unique (hpos : r = 0 ∨ P.p i r ≠ 0)
    (hzero : ∀ t, r < t → P.p i t = 0) : P.control i = r := by
  rcases Nat.lt_trichotomy (P.control i) r with a | a | a
  · have := P.above_control a
    omega
  · exact a
  have := P.at_control (by omega : P.control i ≠ 0)
  exact False.elim (this (hzero _ a))

theorem control_eq {A B : Table h} (e : ∀ r, A.p i r = B.p j r) :
    A.control i = B.control j :=
  A.control_unique (by
    by_cases ez : B.control j = 0
    · exact .inl ez
    · exact .inr (by rw [e]; exact B.at_control ez))
    (fun t ht => by rw [e]; exact B.above_control ht)

def cols (n : Nat) (f : Nat → Nat → Nat) : List (List Nat) :=
  (List.range n).map fun i => (List.range h).map fun r => f (i+1) (r+1)

def toList (P : Table h) := cols (h := h) P.n P.p

def ofList (h : Nat) (a : List (List Nat)) : Table h :=
  build h a.length fun i r => (a.getD (i-1) []).getD (r-1) 0

end Table
end BM
