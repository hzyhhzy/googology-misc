import SCGFixed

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

def Sorted (r : I → O) (L : List I) : Prop := L.Pairwise (fun x y => r y ≤ r x)

def order (r : I → O) (L : List I) := L.mergeSort (fun x y => decide (r y ≤ r x))

@[simp] theorem mem_sort : i ∈ order r L ↔ i ∈ L := List.mem_mergeSort

theorem sorted (r : I → O) (L : List I) : Sorted r (order r L) := by
  unfold Sorted order
  refine List.Pairwise.imp (fun e => of_decide_eq_true e) (List.pairwise_mergeSort ?_ ?_ _)
  · intro x y z h k
    exact decide_eq_true ((of_decide_eq_true k).trans (of_decide_eq_true h))
  · intro x y
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _

def score (k : ℕ) (r : I → O) : List I → O
  | [] => 0
  | i::L => ψ k (r i) + score k r L

theorem score_bound (u : ∀ i ∈ L, r i < κo k) : score k r L < κo (k+1) := by
  induction L with
  | nil => exact Ω_pos _
  | cons i L ih => exact Ω_principal _ (ψ_small _ _) (ih (fun _ h => u _ (List.mem_cons_of_mem _ h)))

theorem score_lt (h : a < κo k) (g : ∀ i ∈ L, r i < a) : score k r L < ψ k a := by
  induction L with
  | nil => exact psi_pos _ _
  | cons i L ih =>
    have p := g i (List.mem_cons_self ..)
    exact psi_principal _ _ (psi_strict (C.base (p.trans h)) p)
      (ih fun _ u => g _ (List.mem_cons_of_mem _ u))

/-- Set membership is enough. Other occurrences equal to the replaced item
may be discarded. -/
structure Edit (i : I) (L M N : List I) : Prop where
  add : ∀ x ∈ M, x ∈ N
  save : ∀ x ∈ L, x ≠ i → x ∈ N
  only : ∀ x ∈ N, x ∈ M ∨ x ∈ L

theorem Edit.congr (h : Edit i L M N) {L' : List I} (d : ∀ x, x ∈ L ↔ x ∈ L') :
    Edit i L' M N :=
  ⟨h.add,fun x a => h.save _ ((d x).mpr a),fun x a => (h.only x a).imp_right (d _).mp⟩

theorem Edit.cons (h : Edit i L M N) (y : I) : Edit i (y::L) M (y::N) := by
  refine ⟨fun _ e => List.mem_cons_of_mem _ (h.add _ e),?_,?_⟩
  · intro x e d
    rcases List.mem_cons.mp e with rfl|e
    · simp
    exact List.mem_cons_of_mem _ (h.save _ e d)
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · simp
  exact (h.only _ e).imp_right (List.mem_cons_of_mem _)

theorem Edit.sorted_cons (h : Edit i L M N) (s : Sorted r (k'::L))
    (b : ∀ x ∈ M, r x < r i) (e : i ∈ L) (u : Sorted r N) : Sorted r (k'::N) := by
  have p := (List.pairwise_cons.mp s).1
  refine List.pairwise_cons.mpr ⟨?_,u⟩
  intro x m
  rcases h.only x m with a|a
  · exact (b _ a).le.trans (p i e)
  exact p _ a

end Queue

end
end SCG.Upper
