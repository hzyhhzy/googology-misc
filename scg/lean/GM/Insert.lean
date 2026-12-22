import GM.Normal

namespace SCG.Buchholz
noncomputable section
open scoped Classical
namespace Hessenberg
variable {a b p q u v α β θ γ : O} {L M N : List O} {i : Idx} {X : Set O}

def ins (p : O) : List O → List O
  | [] => [p]
  | q::L => if q ≤ p then p::q::L else q::ins p L

theorem ins_perm (p : O) (L : List O) : List.Perm (ins p L) (p::L) := by
  induction L with
  | nil => exact .refl _
  | cons q L ih =>
    rw [ins]
    split
    · exact .refl _
    exact (ih.cons q).trans (.swap ..)

theorem ins_nf (d : 0 < p) (u : Principal p) (h : NF L) : NF (ins p L) := by
  induction L with
  | nil => exact NF.one d u
  | cons q L ih =>
    rw [ins]
    split
    next e =>
      refine .cons d u ?_ h
      intro x m
      rcases List.mem_cons.mp m with rfl|k
      · exact e
      exact (h.head.2.2.1 _ k).trans e
    next e =>
      refine .cons h.head.1 h.head.2.1 ?_ (ih h.head.2.2.2)
      intro x m
      rcases List.mem_cons.mp ((ins_perm _ _).mem_iff.mp m) with rfl|k
      · exact le_of_not_ge e
      exact h.head.2.2.1 _ k

theorem ins_first (e : q ≤ p) : ins p (q::L) = p::q::L := by rw [ins,ite_eq_left e]
theorem ins_later (e : p < q) : ins p (q::L) = q::ins p L := by rw [ins,ite_eq_right e.not_ge]

theorem ins_lt (d : 0 < p) (u : Principal p) (h : NF L) (g : NF M)
    (e : val L < val M) : val (ins p L) < val (ins p M) := by
  have l := ins_nf d u h
  have m := ins_nf d u g
  induction M generalizing L with
  | nil => exact (not_lt_of_ge bot_le e).elim
  | cons y M ih =>
    cases L with
    | nil =>
      change val [p] < _
      rcases le_or_gt y p with t|t
      · rw [ins_first t]
        exact add_lt_add_right e _
      rw [ins_later t] at m ⊢
      exact prefix_lt (NF.one d u) m t
    | cons x L =>
      have b : x ≤ y := le_of_not_gt (fun o => (prefix_lt g h o).not_ge e.le)
      rcases le_or_gt y p with t|t
      · rw [ins_first (b.trans t),ins_first t]
        exact add_lt_add_right e _
      rw [ins_later t] at m ⊢
      rcases le_or_gt x p with r|r
      · rw [ins_first r] at l ⊢
        exact prefix_lt l m t
      rw [ins_later r] at l ⊢
      rcases b.eq_or_lt with rfl|a
      · apply add_lt_add_right
        exact ih h.head.2.2.2 g.head.2.2.2 ((add_lt_add_iff_left _).mp e)
          l.head.2.2.2 m.head.2.2.2
      exact prefix_lt l m a

def combine : List O → List O → List O
  | [], M => M
  | x::L,M => ins x (combine L M)

theorem combine_nf (h : NF L) (g : NF M) : NF (combine L M) := by
  induction h with
  | nil => exact g
  | cons d u _ _ ih => exact ins_nf d u ih

theorem combine_perm (L M : List O) : List.Perm (combine L M) (L ++ M) := by
  induction L with
  | nil => exact .refl _
  | cons p L ih => exact (ins_perm _ _).trans (ih.cons _)

theorem combine_lt (h : NF L) (g : NF M) (k : NF N) (e : val M < val N) :
    val (combine L M) < val (combine L N) := by
  induction h with
  | nil => exact e
  | cons d u _ l ih => exact ins_lt d u (combine_nf l g) (combine_nf l k) ih

theorem NF.sorted (h : NF L) : L.Pairwise (fun x y => y ≤ x) := by
  induction h with
  | nil => simp
  | cons _ _ c _ ih => exact List.pairwise_cons.mpr ⟨c,ih⟩

theorem combine_comm (h : NF L) (g : NF M) : combine L M = combine M L :=
  ((combine_perm L M).trans (List.perm_append_comm.trans (combine_perm M L).symm)).eq_of_pairwise
    (fun _ _ _ _ a b => le_antisymm b a) (combine_nf h g).sorted (combine_nf g h).sorted

#print axioms combine_comm
#print axioms combine_lt

end Hessenberg
end
end SCG.Buchholz
