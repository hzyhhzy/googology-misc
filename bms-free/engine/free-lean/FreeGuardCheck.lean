import FreeGuardCert
/-! Decidable comparison with a different finite witness at each changed slot. -/
namespace BM.Table.Free.Guard.Finite
set_option autoImplicit false

abbrev Evidence := List (Book × Set)
def addr (t : List Nat) (i : Nat) : Nat := t[i]?.getD 0

variable {h r a b : Nat} {P Q : Table h} {t : List Nat} {E : Evidence}

def slot (Q : Table h) (E : Evidence) (r a b : Nat) : Prop :=
  a = 0 ∨ a = b ∨ ∃ z ∈ E, test Q r a b z.1 z.2

instance : Decidable (slot Q E r a b) := by unfold slot; infer_instance

def accept (P Q : Table h) (t : List Nat) (E : Evidence) : Prop :=
  addr t 0 = 0 ∧ addr t P.n ≤ Q.n ∧
  ∀ i ∈ List.range (P.n+1),
    (∀ j ∈ List.range i, addr t j < addr t i) ∧
    ∀ r ∈ List.range (h+1), 0 < r →
      slot Q E r (addr t (P.p i r)) (Q.p (addr t i) r)

set_option synthInstance.maxSize 2048 in
instance : Decidable (accept P Q t E) := by unfold accept; infer_instance

theorem accept.cover (z : accept P Q t E) : Cover P Q (addr t) := by
  obtain ⟨e,b,d⟩ := z
  simp only [List.mem_range] at d
  refine ⟨e,b,fun ij hn => (d _ (by omega)).1 _ ij,?_⟩
  intro i hi r hr
  by_cases le : r ≤ h
  · rcases (d i (by omega)).2 r (by omega) hr with w|w|⟨_,_,w⟩
    · exact .inl w
    · exact .inr (.inl w)
    exact .inr (.inr w.reach)
  exact .inl (by rw [P.above (by omega : h < r),e])

theorem accept.rank [Rank h] (z : accept P Q t E) : P ≼ʳ Q :=
  z.cover.rank

end BM.Table.Free.Guard.Finite
#print axioms BM.Table.Free.Guard.Finite.accept.rank
