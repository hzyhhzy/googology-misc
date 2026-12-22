import SCGPriority

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

namespace Queue
variable {I : Type 1} {r : I → O} {L M N : List I} {i k' : I}

theorem head (h : r i < κo k) (b : ∀ x ∈ M, r x < r i) (l : ∀ x ∈ L, r x < r i) :
    ∃ N, Edit i (i::L) M N ∧ Sorted r N ∧ score k r N < score k r (i::L) := by
  refine ⟨order r (M++L),?_,sorted _ _,?_⟩
  · refine ⟨fun x e => mem_sort.mpr (List.mem_append_left _ e),?_,?_⟩
    · intro x e d
      exact mem_sort.mpr (List.mem_append_right _ ((List.mem_cons.mp e).resolve_left d))
    intro x e
    exact (List.mem_append.mp (mem_sort.mp e)).imp_right (List.mem_cons_of_mem _)
  · refine (score_lt h ?_).trans_le le_self_add
    intro x e
    exact (List.mem_append.mp (mem_sort.mp e)).elim (b _) (l _)

theorem replace (h : r i < κo k) (b : ∀ x ∈ M, r x < r i) (L : List I)
    (e : i ∈ L) (s : Sorted r L) :
    ∃ N, Edit i L M N ∧ Sorted r N ∧ score k r N < score k r L := by
  cases L with
  | nil => cases e
  | cons y L =>
    have t := List.pairwise_cons.mp s
    rcases List.mem_cons.mp e with rfl|e
    · cases L with
      | nil => exact head h b (by simp)
      | cons z L =>
        have d := List.pairwise_cons.mp t.2
        rcases (t.1 z (List.mem_cons_self ..)).eq_or_lt with eq|lt
        · have sw : Sorted r (z::i::L) := by
            refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,d.2⟩⟩
            · intro x e
              rcases List.mem_cons.mp e with rfl|e
              · exact eq.ge
              exact d.1 _ e
            · exact fun x e => (d.1 _ e).trans_eq eq
          obtain ⟨N,v,u,q⟩ := replace h b (i::L) (by simp) (List.pairwise_cons.mp sw).2
          refine ⟨z::N,(v.cons z).congr (by intro; simp [or_left_comm]),
            v.sorted_cons sw b (by simp) u,?_⟩
          have g : score k r (z::i::L) = score k r (i::z::L) := by simp [score,eq]
          rw [← g]
          exact add_lt_add_right q _
        apply head h b
        intro x e
        rcases List.mem_cons.mp e with rfl|e
        · exact lt
        exact (d.1 _ e).trans_lt lt
    obtain ⟨N,v,u,q⟩ := replace h b L e t.2
    exact ⟨y::N,v.cons _,v.sorted_cons s b e u,add_lt_add_right q _⟩
termination_by L.length

#print axioms replace

end Queue

end
end SCG.Upper
