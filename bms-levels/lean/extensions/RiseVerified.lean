import RiseExamples
import BMVerified
/-! The formula and random-access interface with the actual
well-founded ordinal rank of matrix expansion. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


variable {C : Plan}

theorem formula_correct (w : C.Valid h) :
    (C.source h).Ordinary ∧ (C.output h).Standard ∧
    rho (C.output h) = rho (C.source h) ∧
    (∀ Q : Table h, Q.Standard → rho Q = rho (C.source h) → Q = C.output h) ∧
    (C.output h).n = 3 * 2 ^ (C.spine.forks C.initial C.initial) ∧
    (∀ i, 0 < i → i ≤ C.width → ∀ r, 0 < r →
      (C.output h).p i r = C.parent i r ∧ (C.output h).depth i r = C.value i r) := by
  refine ⟨w.ordinary,w.normal.std,(equal_iff_rho.mp w.normal.eq).symm,?_,rfl,?_⟩
  · intro Q std eq
    exact (w.normal.unique ⟨std,equal_iff_rho.mpr eq.symm⟩).symm
  intro i hi hi' r hr
  exact ⟨w.parents hi hi' hr,w.values hi hi' hr⟩

theorem query_correct (o : P.Ordinary) (e : recognize P = some C) (method : Method) :
    let Q := P.normalize o method
    Q = C.output h ∧ Q.n = C.width ∧
    (∀ i, 0 < i → i ≤ Q.n → ∀ r, 0 < r →
      Q.p i r = C.parent i r ∧ Q.depth i r = C.value i r) := by
  obtain ⟨l,rfl⟩ := (recognize_iff o.marked).mp e
  have f : (C.source h).normalize o method = C.output h :=
    (normalizeWith_correct _ o method).unique l.normal
  exact ⟨f,by rw [f];rfl,by rw [f];exact (formula_correct l).2.2.2.2.2⟩

theorem exponential {n : Nat} (hn : 4 ≤ n) (method : Method) :
    ∃ P : Table (2*n-5), ∃ o : P.Ordinary, P.n = n ∧ recognize P = some (examplePlan n) ∧
      (P.normalize o method).n = 3 * 2 ^ (n-3) := by
  obtain ⟨v,size,wide⟩ := example_spec hn
  exact ⟨_,v.ordinary,size,v.accepted,(query_correct v.ordinary v.accepted method).2.1.trans wide⟩

end BM.Table.Rise
