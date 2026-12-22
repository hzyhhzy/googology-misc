import SCGHull

namespace SCG.Buchholz
noncomputable section
open scoped Classical
namespace Hessenberg
variable {a b p q u v α β θ γ : O} {L M N : List O} {i : Idx} {X : Set O}

/-- Additive normal form. We store each principal summand as an ordinal,
with repetitions, without needing to take logarithms of ordinal names. -/
inductive NF : List O → Prop
  | nil : NF []
  | cons {p : O} {L : List O} : 0 < p → Principal p → (∀ q ∈ L, q ≤ p) → NF L → NF (p::L)

def val : List O → O
  | [] => 0
  | p::L => p + val L

theorem NF.one (d : 0 < p) (h : Principal p) : NF [p] :=
  .cons d h (by simp) .nil

theorem NF.head (g : NF (p::L)) : 0 < p ∧ Principal p ∧ (∀ q ∈ L, q ≤ p) ∧ NF L := by
  cases g
  exact ⟨by assumption,by assumption,by assumption,by assumption⟩

theorem member (h : p ∈ L) : p ≤ val L := by
  induction L with
  | nil => cases h
  | cons q L ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact le_self_add
    exact (ih e).trans le_add_self

theorem below (d : 0 < p) (h : Principal p) (b : ∀ x ∈ L, x < p) : val L < p := by
  induction L with
  | nil => exact d
  | cons q L ih =>
    exact h (b _ (List.mem_cons_self ..)) (ih fun _ e => b _ (List.mem_cons_of_mem _ e))

theorem prefix_lt (h : NF (p::L)) (g : NF (q::M)) (e : p < q) :
    val (p::L) < val (q::M) := by
  refine (below g.head.1 g.head.2.1 ?_).trans_le (show q ≤ val (q::M) from le_self_add)
  intro x a
  rcases List.mem_cons.mp a with rfl|m
  · exact e
  exact (h.head.2.2.1 x m).trans_lt e

theorem prefix_pos (h : NF (p::L)) : 0 < val (p::L) :=
  h.head.1.trans_le le_self_add

theorem unique (h : NF L) (g : NF M) (e : val L = val M) : L = M := by
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => rfl
    | cons => exact absurd e (prefix_pos g).ne
  | cons p L ih =>
    cases M with
    | nil => exact absurd e (prefix_pos h).ne'
    | cons q M =>
      rcases lt_trichotomy p q with d|rfl|d
      · exact absurd e (prefix_lt h g d).ne
      · exact congrArg (List.cons p) (ih h.head.2.2.2 g.head.2.2.2 (add_left_cancel e))
      exact absurd e (prefix_lt g h d).ne'

theorem join (h : NF L) (g : NF M) :
    ∃ N, NF N ∧ val N = val L + val M ∧ ∀ x ∈ N, x ∈ L ∨ x ∈ M := by
  cases M with
  | nil => exact ⟨L,h,(add_zero _).symm,fun _ m => Or.inl m⟩
  | cons q M =>
    induction L with
    | nil => exact ⟨_,g,(zero_add _).symm,fun _ m => Or.inr m⟩
    | cons p L ih =>
      rcases lt_or_ge p q with d|d
      · refine ⟨_,g,?_,fun _ m => Or.inr m⟩
        have t : val (p::L) < q := by
          apply below g.head.1 g.head.2.1
          intro x a
          rcases List.mem_cons.mp a with rfl|e
          · exact d
          exact (h.head.2.2.1 _ e).trans_lt d
        change q + val M = val (p::L) + (q + val M)
        rw [← add_assoc,g.head.2.1.add_eq_right t]
      obtain ⟨N,s,v,b⟩ := ih h.head.2.2.2
      refine ⟨p::N,.cons h.head.1 h.head.2.1 ?_ s,?_,?_⟩
      · intro x a
        rcases b _ a with m|m
        · exact h.head.2.2.1 _ m
        rcases List.mem_cons.mp m with rfl|e
        · exact d
        exact (g.head.2.2.1 _ e).trans d
      · change p + val N = (p + val L) + val (q::M)
        rw [v,add_assoc]
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact Or.inl (List.mem_cons_self ..)
      exact (b x m).imp_left (List.mem_cons_of_mem _)

theorem exists_nf (a : O) : ∃ L, NF L ∧ val L = a := by
  by_cases d : a = 0
  · exact ⟨[],.nil,d.symm⟩
  by_cases h : Principal a
  · exact ⟨[a],.one (bot_lt_iff_ne_bot.mpr d) h,add_zero _⟩
  obtain ⟨u,v,l,k,w⟩ : ∃ u v, u < a ∧ v < a ∧ a ≤ u+v := by
    by_contra z
    exact h (fun x y => by
      intro e f
      exact lt_of_not_ge (fun n => z ⟨_,_,e,f,n⟩))
  obtain ⟨r,e⟩ := exists_add_of_le l.le
  have t : r < a := ((add_le_add_iff_left u).mp (e ▸ w : u+r ≤ u+v)).trans_lt k
  obtain ⟨L,g,o⟩ := exists_nf u
  obtain ⟨M,b,c⟩ := exists_nf r
  obtain ⟨N,m,n,_⟩ := join g b
  exact ⟨N,m,n.trans (by rw [o,c,← e])⟩
termination_by a

def terms (a : O) := (exists_nf a).choose

theorem normal (a : O) : NF (terms a) := (exists_nf a).choose_spec.1

@[simp] theorem restores (a : O) : val (terms a) = a := (exists_nf a).choose_spec.2

#print axioms normal

end Hessenberg
end
end SCG.Buchholz
