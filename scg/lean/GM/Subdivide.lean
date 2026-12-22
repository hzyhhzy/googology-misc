import GM.Slots

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

open Queue

namespace Slots
variable {I J : Type} (L : Slots P I)

/-- One distinguished side may have any finite number of preimages.
Every one of those preimages must have a strictly smaller counter.
The other old sides may have zero or one preimage. -/
theorem shrink [Finite J] (i : I) (f : J → I)
    (inj : ∀ x y, f x = f y → f x ≠ i → x = y)
    (r : J → O) (stay : ∀ z, f z ≠ i → r z = L.cost (f z))
    (drop : ∀ z, f z = i → r z < L.cost i)
    (ctrl : ∀ z, f z = i → ∀ s, Hull Λ (P.names s) (r z)) :
    ∃ M : Slots P J, M.value < L.value ∧ ∀ z, M.cost z = r z := by
  let _ := Fintype.ofFinite J
  obtain ⟨n,h⟩ := L.fresh
  let g : J → SlotCost := fun z => (n+(Fintype.equivFin J z).val,r z)
  have e (z) (k) : g z ≠ L.place k := by
    intro q
    have u := h _ (L.mem k)
    rw [← q] at u
    exact (Nat.not_lt_of_le (Nat.le_add_right ..)) u
  let V := Finset.univ.filter (fun z => f z = i)
  let M := V.toList.map g
  have item {t} (m : t ∈ M) : ∃ z, f z = i ∧ g z = t := by
    obtain ⟨z,d,rfl⟩ := List.mem_map.mp m
    exact ⟨z,(Finset.mem_filter.mp (Finset.mem_toList.mp d)).2,rfl⟩
  have a := L.valid _ (L.mem i)
  have v (t) (m : t ∈ M) : t.2 < L.cost i ∧ ∀ s, Hull Λ (P.names s) t.2 := by
    obtain ⟨z,b,rfl⟩ := item m
    exact ⟨drop z b,ctrl z b⟩
  obtain ⟨N,k,b,d⟩ := Queue.replace (r := Prod.snd) a.1
    (M := M) (fun _ h => (v _ h).1) L.pool (L.mem i) L.sorted
  let p (z : J) := if f z = i then g z else L.place (f z)
  have ok : ∀ t ∈ N, t.2 < κo (j+1) ∧ ∀ s, Hull Λ (P.names s) t.2 := by
    intro t m
    rcases k.only t m with t'|t'
    · exact ⟨(v _ t').1.trans a.1,(v _ t').2⟩
    exact L.valid _ t'
  have mem : ∀ z, p z ∈ N := by
    intro z
    unfold p
    split
    · exact k.add _ (List.mem_map.mpr ⟨z,by simp [V, ‹f z = i›],rfl⟩)
    exact k.save _ (L.mem _) (fun q => ‹f z ≠ i› (L.inj q))
  have mon : Function.Injective p := by
    intro z t q
    unfold p at q
    split at q <;> split at q
    · apply (Fintype.equivFin J).injective
      exact Fin.ext (Nat.add_left_cancel (show n+_ = n+_ from congrArg Prod.fst q))
    · exact (e _ _ q).elim
    · exact (e _ _ q.symm).elim
    exact inj _ _ (L.inj q) ‹_›
  refine ⟨⟨N,b,ok,p,mem,mon⟩,d,?_⟩
  intro z
  change (p z).2 = _
  unfold p
  split
  · rfl
  exact (stay z ‹_›).symm

#print axioms shrink
end Slots

end
end SCG.Upper
