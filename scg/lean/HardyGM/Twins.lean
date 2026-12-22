import HardyGM.Stages
import GM.BoundedTree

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

/-- Finite signatures available within a single local decomposition.
    No bound on the number of occurrences of an identical signature. -/
structure Signatures (U : Layers A) where
  Key : Type
  tag : A → Key
  allowed : A → Set Key
  finite : ∀ x, (allowed x).Finite
  mem : ∀ x, tag x ∈ allowed x
  sub : ∀ {x y}, U.edge x y → allowed y ⊆ allowed x

namespace Signatures
variable {U : Layers A} (C : Signatures U)

def count (x : A) := (C.allowed x).ncard

theorem path_sub {r : ℕ} (h : U.Path r x y) : C.allowed y ⊆ C.allowed x := by
  induction h with
  | one h => exact C.sub h
  | more e _ _ ih => exact ih.trans (C.sub e)

/-- Equal signatures that can be substituted along a path with no smaller
    intermediate level. -/
structure Twin (x y : A) : Prop where
  level : U.level y = U.level x
  tag : C.tag y = C.tag x
  path : x = y ∨ U.Path (U.level x) x y

variable {C}

theorem Twin.refl (x : A) : C.Twin x x := ⟨rfl,rfl,.inl rfl⟩

theorem Twin.trans (h : C.Twin x y) (g : C.Twin y z) : C.Twin x z := by
  refine ⟨g.level.trans h.level,g.tag.trans h.tag,?_⟩
  rcases h.path with rfl|p
  · exact g.path
  rcases g.path with rfl|q
  · exact .inr p
  exact .inr (p.trans h.level.ge (q.mono h.level.ge))

variable (C)

theorem terminal (x : A) :
    ∃ y, C.Twin x y ∧ ∀ z, C.Twin y z → y = z := by
  by_cases t : ∀ z, C.Twin x z → x = z
  · exact ⟨x,.refl _,t⟩
  push Not at t
  obtain ⟨y,w,n⟩ := t
  have l := (w.path.resolve_left n).drop
  obtain ⟨z,w',g⟩ := terminal y
  exact ⟨z,w.trans w',g⟩
termination_by U.size x
decreasing_by exact l

def rep (x : A) := (C.terminal x).choose

theorem twin (x : A) : C.Twin x (C.rep x) := (C.terminal x).choose_spec.1

theorem last (x : A) (h : C.Twin (C.rep x) y) : C.rep x = y :=
  (C.terminal x).choose_spec.2 _ h

def edge (x y : A) := U.edge (C.rep x) y

theorem expand (e : C.edge x y) (q : r ≤ U.level x) : U.Path r x y := by
  have w := C.twin x
  rcases w.path with t|p
  · exact t.symm ▸ (show U.Path r (C.rep x) y from .one e)
  exact (p.mono q).trans (q.trans w.level.ge) (.one e)

theorem count_sub (e : C.edge x y) : C.count y ≤ C.count x :=
  Set.ncard_le_ncard (C.path_sub (C.expand e (Nat.zero_le _))) (C.finite _)

def available (r : ℕ) (x : A) : Set C.Key :=
  {v | r ≤ U.level x ∧ ∃ y, C.tag y = v ∧ U.level y = r ∧ (x = y ∨ U.Path r x y)}

theorem bounded (r : ℕ) (x : A) : C.available r x ⊆ C.allowed x := by
  rintro _ ⟨_,y,rfl,_,rfl|p⟩
  · exact C.mem _
  exact C.path_sub p (C.mem y)

theorem shrink (e : C.edge x y) (q : r ≤ U.level x) : C.available r y ⊆ C.available r x := by
  rintro _ ⟨u,z,h,l,k⟩
  refine ⟨q,z,h,l,.inr ?_⟩
  rcases k with rfl|p
  · exact C.expand e q
  exact (C.expand e q).trans u p

theorem absent (e : C.edge x y) : C.tag x ∉ C.available (U.level x) y := by
  rintro ⟨u,z,h,l,k⟩
  have w := C.twin x
  have b : U.Path (U.level x) (C.rep x) z := by
    rcases k with rfl|p
    · exact .one e
    exact .more e u p
  have a := C.last x (y := z)
    ⟨l.trans w.level.symm,h.trans w.tag.symm,.inr (b.mono w.level.le)⟩
  exact (U.size (C.rep x)).lt_irrefl (a.symm ▸ b.drop)

def digit (r : ℕ) (x : A) := (C.available r x).ncard

theorem digit_le (r : ℕ) (x : A) : C.digit r x ≤ C.count x :=
  Set.ncard_le_ncard (C.bounded r x) (C.finite _)

theorem digit_mono (e : C.edge x y) (l : r ≤ U.level x) : C.digit r y ≤ C.digit r x :=
  Set.ncard_le_ncard (C.shrink e l) ((C.finite x).subset (C.bounded _ _))

theorem digit_lt (e : C.edge x y) : C.digit (U.level x) y < C.digit (U.level x) x := by
  refine Set.ncard_lt_ncard ⟨C.shrink e le_rfl,fun p => C.absent e (p ?_)⟩
    ((C.finite x).subset (C.bounded _ _))
  exact ⟨le_rfl,x,rfl,rfl,.inl rfl⟩

end Signatures

#print axioms Signatures.digit_lt

end
end SCG.Hardy
