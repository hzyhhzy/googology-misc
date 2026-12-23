import FreeGuardPairs
/-! Executable, pairwise witnesses for the same cover theorem. -/
namespace BM.Table.Free.Guard.Pairs
open Finite (mute addr)
set_option autoImplicit false
variable {h r a b : Nat} {P Q : Table h} {t : List Nat} {E : Evidence}
variable {L : Book} {K : Keys}

def verify (Q : Table h) (r a b : Nat) (L : Book) (D : Index) (K : Keys) : Prop :=
  r ≤ h ∧ 0 < a ∧ a < Q.n ∧ Finite.tag a b ∈ K ∧
  (∀ i ∈ List.range (Q.n+1), 0 < i → fits h r D (Finite.tag a i) (Finite.tag a ∘ Q.p i)) ∧
  checks h r a L D K

set_option synthInstance.maxSize 2048 in
instance {D : Index} : Decidable (verify Q r a b L D K) := by
  unfold verify
  infer_instance

def test (Q : Table h) (r a b : Nat) (L : Book) (K : Keys) : Prop :=
  verify Q r a b L (index L) K

instance : Decidable (test Q r a b L K) := inferInstanceAs
  (Decidable (verify Q r a b L (index L) K))

theorem test.reach (z : test Q r a b L K) : Reach Q r a b := by
  obtain ⟨rh,ha,an,k,d,w⟩ := z
  refine ⟨model rh w,Finite.tag a,⟨?_,ha,an,?_,?_,?_⟩,k⟩
  · simp [Finite.tag,ha]
  · intro i ia
    change mute (Finite.tag a i) = Finite.tag a i
    simp only [Finite.tag,if_pos ia,mute];omega
  · intro i _
    change Finite.tag a i = 2*a+1 ↔ i = a
    unfold Finite.tag
    split <;> omega
  intro i pi hi _
  exact d _ (List.mem_range.mpr (by omega)) pi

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

end BM.Table.Free.Guard.Pairs
#print axioms BM.Table.Free.Guard.Pairs.accept.rank
