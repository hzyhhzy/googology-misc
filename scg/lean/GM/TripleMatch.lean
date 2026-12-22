import GM.Triple

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

namespace Triple
variable {m n : ℕ} {Ω : Type} [Preorder Ω]
  {T : Triple m Ω} {U : Triple n Ω}
  {f : ℕ → Set ℕ} {g : Option ℕ → Option ℕ}

theorem at_index (a : IsExpansion T.patch U.patch f g)
    {i : Option (Fin m)} {j : Option (Fin n)} (e : g (key i) = key j) (b : Slot) :
    U.socket j b ∈ f (T.socket i b) := by
  have u : b.val < (T.patch.μ (key i)).length := by simp
  have v : b.val < (U.patch.μ (g (key i))).length := by rw [e];simp
  have h := a.μ_mem (key i) (T.edge i) b.val u v
  simp only [e,list_key,List.getElem_ofFn] at h
  exact h

theorem aligned_label (a : IsExpansion T.patch U.patch f g)
    {i : Option (Fin m)} {j : Option (Fin n)} (e : g (key i) = key j) :
    T.label i ≤ U.label j := by
  have h := a.φ_le _ (T.edge i)
  rwa [e,label_key,label_key] at h

theorem root_iff (a : IsExpansion T.patch U.patch f g)
    (r : ∀ i j, T.label i ≤ U.label j → (i = none ↔ j = none)) :
    ∃ φ : Fin m → Fin n, Function.Injective φ ∧
        ∀ i : Option (Fin m), g (key i) = key (Option.map φ i) := by
  have get (i : Option (Fin m)) : ∃ j : Option (Fin n), g (key i) = key j := by
    obtain ⟨j,l⟩ := a.edge_mem _ (T.edge i)
    exact ⟨j,l.symm⟩
  have pick (i : Fin m) : ∃ j : Fin n, g (key (some i)) = key (some j) := by
    obtain ⟨_|j,e⟩ := get (some i)
    · exact (Option.some_ne_none i ((r _ _ (aligned_label a e)).mpr rfl)).elim
    exact ⟨j,e⟩
  choose φ k using pick
  refine ⟨φ,?_,?_⟩
  · intro i j d
    have h := a.edge_injOn (T.edge (some i)) (T.edge (some j))
      ((k i).trans (by rw [d,k]))
    exact Option.some.inj (key_inj h)
  rintro (_|i)
  · obtain ⟨j,e⟩ := get none
    rw [(r _ _ (aligned_label a e)).mp rfl] at e
    exact e
  exact k i

theorem joined_at (a : IsRealizableExpansion T.patch U.patch f g)
    {φ : Fin m → Fin n} (p : ∀ i : Option (Fin m), g (key i) = key (Option.map φ i))
    {v : ℕ} (h : v ∈ T.joints) :
    Joined (fun u w => ∃ i ∉ Set.range φ, ∃ a b,
        U.socket (some i) a = u ∧ U.socket (some i) b = w) (f v) := by
  apply branch_joined a (u := v) h
  rintro _ ⟨i,rfl⟩ l u w x y
  obtain ⟨b,rfl⟩ := (U.at_key i u).mp x
  obtain ⟨c,rfl⟩ := (U.at_key i w).mp y
  cases i with
  | none => exact (l ⟨_,T.edge none,p none⟩).elim
  | some i =>
    refine ⟨i,?_,b,c,rfl,rfl⟩
    rintro ⟨j,rfl⟩
    exact l ⟨_,T.edge (some j),p (some j)⟩

#print axioms root_iff
#print axioms joined_at

end Triple

end
end SCG.GMT
