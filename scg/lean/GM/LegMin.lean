import GM.LegMove

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
namespace Trip
variable {T : Trip G r}

def tight (T : Trip G r) : Prop :=
  (∀ t : Trip G r, T.cost ≤ t.cost) ∧ ∀ t : Trip G r, t.cost = T.cost →
    (T.A ∪ T.B)ᶜ.ncard ≤ (t.A ∪ t.B)ᶜ.ncard

omit [Fintype V] in
theorem choose_min (h : Nonempty (Trip G r)) : ∃ T : Trip G r, T.tight := by
  have e : ∃ i, ∃ t : Trip G r, t.cost = i := ⟨_,h.some,rfl⟩
  have f : ∃ i, ∃ t : Trip G r, t.cost = Nat.find e ∧ (t.A ∪ t.B)ᶜ.ncard = i := by
    obtain ⟨t,k⟩ := Nat.find_spec e
    exact ⟨_,t,k,rfl⟩
  obtain ⟨t,c,d⟩ := Nat.find_spec f
  refine ⟨t,fun w => c.le.trans (Nat.find_min' e ⟨w,rfl⟩),?_⟩
  exact fun w l => d.le.trans (Nat.find_min' f ⟨w,l.trans c,rfl⟩)

omit [Fintype V] in
theorem tight.swap (h : T.tight) : T.swap.tight := by
  refine ⟨h.1,?_⟩
  intro t l
  change (T.B ∪ T.A)ᶜ.ncard ≤ _
  rw [union_comm]
  exact h.2 t l

omit [Fintype V] in
theorem covered (T : Trip G r) (a : G.Adj r x) : ∃ i, x ∈ T.strip i := by
  choose f b u using T.initial
  have p : Function.Injective f := by
    intro i j n
    by_contra k
    exact T.apart _ _ k _ (b i) (n.symm ▸ b j)
  obtain ⟨q,w⟩ := number u p
  obtain ⟨j,rfl⟩ := a
  have p := w (q.symm j)
  rw [q.apply_symm_apply] at p
  exact ⟨q.symm j,show N G r j ∈ T.strip (q.symm j) by rw [p]; exact b _⟩

omit [Fintype V] in
theorem root_off (T : Trip G r) : ¬near G r T.A := by
  rintro ⟨y,b,d⟩
  obtain ⟨i,k⟩ := T.covered d
  exact T.clearA i _ (List.mem_cons_of_mem _ k) b

theorem tight.block (h : T.tight) (u : near G x T.A) (a : x ∉ T.A ∪ T.B) :
    x ∈ range T.s := by
  by_contra b
  have f (i) : x ∉ r :: T.strip i := by
    intro e
    rcases List.mem_cons.mp e with rfl|e
    · exact T.root_off u
    rcases List.mem_append.mp e with l|l
    · obtain ⟨t,k⟩ := shorten T l u
      exact k.not_ge (h.1 t)
    exact b ⟨i,(List.mem_singleton.mp l).symm⟩
  let t : Trip G r := {T with
    A := insert x T.A
    left := u.insert T.left
    diff := disjoint_insert_left.mpr ⟨fun b => a (Or.inr b),T.diff⟩
    clearA := by
      intro i y l k
      rcases k with k|k
      · exact f i (k ▸ l)
      exact T.clearA i y l k
    hitA := fun i => (T.hitA i).mono (subset_insert _ _)
  }
  have e : (t.A ∪ t.B)ᶜ ⊂ (T.A ∪ T.B)ᶜ := by
    exact ⟨compl_subset_compl.mpr (union_subset_union (subset_insert _ _) Subset.rfl),
      fun p => p a (Or.inl (Or.inl rfl))⟩
  exact (ncard_lt_ncard e).not_ge (h.2 t rfl)

#print axioms tight.block

end Trip

end Cubic

end
end SCG.GMT
