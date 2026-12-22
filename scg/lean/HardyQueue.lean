import HardySized
import SCGQueueEdit

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}

open Queue
variable {I : Type 1} {r : I → O} {L M N : List I} {i y : I}

def load (w : I → ℕ) (L : List I) := (L.map w).sum

@[simp] theorem load_nil (w : I → ℕ) : load w [] = 0 := rfl

@[simp] theorem load_cons (w : I → ℕ) (i : I) (L : List I) :
    load w (i::L) = w i + load w L := by simp [load]

theorem load_mem {w : I → ℕ} (u : i ∈ L) : w i ≤ load w L := by
  induction L with
  | nil => cases u
  | cons j L ih =>
    rw [load_cons]
    rcases List.mem_cons.mp u with rfl|u
    · exact Nat.le_add_right ..
    exact (ih u).trans (Nat.le_add_left ..)

theorem sorted_load (r : I → O) (L : List I) (w : I → ℕ) :
    load w (order r L) = load w L :=
  ((List.mergeSort_perm L _).map w).sum_eq

/-- A quantitative strengthening of Queue.replace. Every retained item
is charged once to either the old queue or the inserted list. -/
theorem head_load (w : I → ℕ) (h : r i < κo k) (b : ∀ x ∈ M, r x < r i)
    (l : ∀ x ∈ L, r x < r i) :
    ∃ N, Edit i (i::L) M N ∧ Sorted r N ∧ score k r N < score k r (i::L) ∧
      load w N ≤ load w (i::L) + load w M := by
  refine ⟨order r (M++L),?_,sorted _ _,?_,?_⟩
  · refine ⟨fun x e => mem_sort.mpr (List.mem_append_left _ e),?_,?_⟩
    · intro x e d
      exact mem_sort.mpr (List.mem_append_right _ ((List.mem_cons.mp e).resolve_left d))
    intro x e
    exact (List.mem_append.mp (mem_sort.mp e)).imp_right (List.mem_cons_of_mem _)
  · refine (score_lt h ?_).trans_le le_self_add
    intro x e
    exact (List.mem_append.mp (mem_sort.mp e)).elim (b _) (l _)
  rw [sorted_load,load_cons]
  unfold load
  rw [List.map_append,List.sum_append]
  omega

theorem replace_load (w : I → ℕ) (h : r i < κo k) (b : ∀ x ∈ M, r x < r i)
    (L : List I) (e : i ∈ L) (s : Sorted r L) :
    ∃ N, Edit i L M N ∧ Sorted r N ∧ score k r N < score k r L ∧
      load w N ≤ load w L + load w M := by
  cases L with
  | nil => cases e
  | cons y L =>
    have t := List.pairwise_cons.mp s
    rcases List.mem_cons.mp e with rfl|e
    · cases L with
      | nil => exact head_load w h b (by simp)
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
          obtain ⟨N,v,u,q,c⟩ := replace_load w h b (i::L) (by simp) (List.pairwise_cons.mp sw).2
          refine ⟨z::N,(v.cons z).congr (by intro; simp [or_left_comm]),
            v.sorted_cons sw b (by simp) u,?_,?_⟩
          · have g : score k r (z::i::L) = score k r (i::z::L) := by simp [score,eq]
            rw [← g]
            exact add_lt_add_right q _
          simp only [load_cons] at c ⊢
          omega
        apply head_load w h b
        intro x e
        rcases List.mem_cons.mp e with rfl|e
        · exact lt
        exact (d.1 _ e).trans_lt lt
    obtain ⟨N,v,u,q,c⟩ := replace_load w h b L e t.2
    refine ⟨y::N,v.cons _,v.sorted_cons s b e u,add_lt_add_right q _,?_⟩
    rw [load_cons,load_cons]
    omega
termination_by L.length

#print axioms replace_load

end
end SCG.Hardy
