import BMVerified

/-!
Well-foundedness and existence for arbitrary backwards addresses.
These statements precede the algorithm and do not assume a parent path.
-/
namespace BM.Table.Parents
set_option autoImplicit false
variable {h : Nat} {P Q : Table h}

theorem expansion_wf (h : Nat) : WellFounded (@Step h) :=
  step_wf h

theorem no_infinite_chain (f : Nat → Table h) :
    ¬ ∀ i, Step (f (i+1)) (f i) := by
  intro bad
  have descend (X : Table h) : ∀ n, f n = X → False := by
    induction X using (step_wf h).induction with
    | h X ih =>
      intro n eq
      subst X
      exact ih _ (bad n) _ rfl
  exact descend _ 0 rfl

theorem diagonal_bound (P : Table h) : rho P ≤ rho (diag h P.n) :=
  not_lt.mp P.diag_bound

theorem exists_unique (P : Table h) : ∃! S : Table h, S.Standard ∧ rho S = rho P := by
  obtain ⟨S,st,eq,uniq⟩ := standard_existence P
  refine ⟨S,⟨st,(equal_iff_rho.mp eq).symm⟩,?_⟩
  intro T ht
  exact (uniq _ ht.1 (equal_iff_rho.mpr ht.2.symm)).symm

end BM.Table.Parents
