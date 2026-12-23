import FreeThin
/-!
A nondecreasing map between arbitrary backwards tables. A whole block of
the source can be represented by a single call at a specified row in the target.
The call reuses an earlier interval. Different calls need not use the same
template, and the target may have additional columns and positive edges.
-/
namespace BM.Table.Free.Return
open Emb
set_option autoImplicit false
variable {h i j k a b r s t u : Nat} {A B C P Q : Table h} {f g D E : Nat → Nat}

/-- First column with its given image. -/
def Head (f : Nat → Nat) (i : Nat) : Prop := f (i-1) < f i

/-- An ordinary position can only address the start of a block.
A cut above a block's chosen row must address a singleton. -/
def Edge (A B : Table h) (f D : Nat → Nat) (i r : Nat) : Prop :=
  Head f (A.p i r) ∧
  (D (A.p i r) < r → f (A.p i r) < f (A.p i r+1)) ∧
  B.p (f i) r = f (A.p i r)

/-- Column i inside a block at a can be read from the interval at t.
Only positive source entries have to agree. -/
structure Body (A B : Table h) (f D : Nat → Nat) (i a t : Nat) : Prop where
  first : Head f a
  lt : a < i
  same : f a = f i
  level : 0 < D a
  flat : ∀ r, D a ≤ r → A.p a r = 0
  call : B.p (f a) (D a) = t
  pos : 0 < t
  before : t + (i-a) < f a
  link : ∀ r, 0 < r → 0 < A.p i r →
    a ≤ A.p i r ∧ B.p (t+(i-a)) r = t+(A.p i r-a)

structure Maps (A B : Table h) (f D : Nat → Nat) : Prop where
  zero : f 0 = 0
  bound : f A.n ≤ B.n
  mono : ∀ {i j}, i ≤ j → j ≤ A.n → f i ≤ f j
  edge : ∀ {i}, i ≤ A.n → Head f i → ∀ r, 0 < r → 0 < A.p i r → Edge A B f D i r
  body : ∀ {i}, 0 < i → i ≤ A.n → ¬ Head f i → ∃ a t, Body A B f D i a t

theorem Head.pos (v : Head f i) : 0 < i := by
  by_cases z : i = 0
  · subst i; exact False.elim (Nat.lt_irrefl _ v)
  omega

theorem Head.image (v : Head f i) : 0 < f i := by
  unfold Head at v; omega

theorem Maps.lt (m : Maps A B f D) (hj : Head f j) (ij : i < j) (jn : j ≤ A.n) :
    f i < f j :=
  Nat.lt_of_le_of_lt (m.mono (by omega : i ≤ j-1) (by omega)) hj

theorem Maps.unique (m : Maps A B f D) (x : Head f i) (y : Head f j)
    (hi : i ≤ A.n) (hj : j ≤ A.n) (e : f i = f j) : i = j := by
  rcases Nat.lt_trichotomy i j with p|p|p
  · exact False.elim (Nat.ne_of_lt (m.lt y p hj) e)
  · exact p
  exact False.elim (Nat.ne_of_lt (m.lt x p hi) e.symm)

theorem Maps.within (m : Maps A B f D) (hi : i ≤ A.n) : f i ≤ B.n :=
  Nat.le_trans (m.mono hi (Nat.le_refl _)) m.bound

theorem Maps.cut (m : Maps A B f D) (p : Pre C B) (e : f A.n ≤ C.n) : Maps A C f D := by
  refine ⟨m.zero,e,m.mono,?_,?_⟩
  · intro i hi v r hr x
    obtain ⟨l,d,h⟩ := m.edge hi v r hr x
    exact ⟨l,d,(p.eq (Nat.le_trans (m.mono hi (Nat.le_refl _)) e) r).trans h⟩
  intro i pi hi v
  obtain ⟨a,t,w⟩ := m.body pi hi v
  have b : f a ≤ C.n := w.same.symm ▸ Nat.le_trans (m.mono hi (Nat.le_refl _)) e
  refine ⟨a,t,w.first,w.lt,w.same,w.level,w.flat,(p.eq b (D a)).trans w.call,w.pos,w.before,?_⟩
  intro r hr u
  obtain ⟨d,z⟩ := w.link r hr u
  exact ⟨d,(p.eq (Nat.le_trans (Nat.le_of_lt w.before) b) r).trans z⟩

/-- Keep a prefix of A when the target retains all cells used by it. -/
theorem Maps.trim (m : Maps A B f D) (p : Pre P A) (e : f P.n ≤ Q.n)
    (d : ∀ i, i ≤ f P.n → ∀ r, Q.p i r = B.p i r) : Maps P Q f D := by
  have n := p.le
  refine ⟨m.zero,e,fun a b => m.mono a (Nat.le_trans b n),?_,?_⟩
  · intro i hi v r hr z
    rw [p.eq hi] at z
    unfold Edge
    rw [p.eq hi,d _ (m.mono hi n)]
    exact m.edge (Nat.le_trans hi n) v r hr z
  intro i pi hi v
  obtain ⟨a,t,w⟩ := m.body pi (Nat.le_trans hi n) v
  have b : f a ≤ f P.n := w.same.symm ▸ m.mono hi n
  refine ⟨a,t,w.first,w.lt,w.same,w.level,?_,(d _ b (D a)).trans w.call,w.pos,w.before,?_⟩
  · intro r hr; exact (p.eq (Nat.le_trans (Nat.le_of_lt w.lt) hi) r).trans (w.flat r hr)
  intro r hr u
  rw [p.eq hi] at u ⊢
  rw [d _ (Nat.le_trans (Nat.le_of_lt w.before) b)]
  exact w.link r hr u

theorem Maps.drop (m : Maps A B f D) (v : Head f A.n) : Maps A.drop B.drop f D := by
  have n := m.bound
  have le : f A.drop.n ≤ B.drop.n := by
    rw [drop_n,drop_n]; unfold Head at v; omega
  exact m.trim (A.take_pre _) le (fun _ hi => (B.take_pre _).eq (Nat.le_trans hi le))

end BM.Table.Free.Return
