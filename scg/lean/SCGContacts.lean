import SCGDiscClique
import SCGMass

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
namespace Density

variable {V : Type} {G : Graph V} {p q r s : Finset (Set V)}
  {a b c u v : Set V} {x y : V} {i j k : ℕ}

/-- The neighbours of a connected set include itself when present.
This convention makes the change under contraction particularly simple. -/
def nbr (G : Graph V) (s : Finset (Set V)) (a : Set V) :=
  s.filter (Touches G.Adj a)

def score (G : Graph V) (s : Finset (Set V)) :=
  ∑ a ∈ s, (nbr G s a).card

theorem flip (h : Touches G.Adj a b) : Touches G.Adj b a :=
  h.symm (fun _ _ r => r.symm)

theorem self (h : Joined G.Adj a) : Touches G.Adj a a := by
  obtain ⟨x,h⟩ := h.some
  exact Touches.meet h h

@[simp] theorem mem : b ∈ nbr G s a ↔ b ∈ s ∧ Touches G.Adj a b := mem_filter

theorem nbr_insert (G : Graph V) (h : a ∉ s) (b : Set V) :
    (nbr G (insert a s) b).card =
      (nbr G s b).card + if Touches G.Adj a b then 1 else 0 := by
  by_cases t : Touches G.Adj a b
  · have v : a ∉ nbr G s b := fun m => h (mem.mp m).1
    rw [ite_eq_left t]
    unfold nbr at v ⊢
    rw [filter_insert,ite_eq_left (flip t),card_insert_of_notMem v]
  have e : ¬Touches G.Adj b a := fun g => t (flip g)
  simp [nbr,filter_insert,e,t]

theorem score_insert (h : a ∉ s) (u : Joined G.Adj a) :
    score G (insert a s) = score G s + 2*(nbr G s a).card + 1 := by
  unfold score
  rw [sum_insert h,nbr_insert G h,ite_eq_left (self u)]
  simp_rw [nbr_insert G h]
  rw [sum_add_distrib,sum_boole,Nat.cast_id]
  change (nbr G s a).card + 1 + (score G s + (nbr G s a).card) = score G s + 2*(nbr G s a).card + 1
  omega

theorem nbr_union (G : Graph V) (s : Finset (Set V)) (a b : Set V) :
    nbr G s (a ∪ b) = nbr G s a ∪ nbr G s b := by
  ext u
  simp only [mem,mem_union]
  constructor
  · rintro ⟨h,x,hx,y,hy,r⟩
    rcases hx with hx|hx
    · exact .inl ⟨h,x,hx,y,hy,r⟩
    exact .inr ⟨h,x,hx,y,hy,r⟩
  rintro (⟨h,t⟩|⟨h,t⟩)
  · exact ⟨h,t.mono Set.subset_union_left (Set.Subset.refl _)⟩
  exact ⟨h,t.mono Set.subset_union_right (Set.Subset.refl _)⟩

theorem contract_count (ha : a ∉ r) (hb : b ∉ r) (hu : a ∪ b ∉ r) (e : a ≠ b)
    (u : Joined G.Adj a) (v : Joined G.Adj b) (t : Touches G.Adj a b) :
    score G (insert a (insert b r)) =
      score G (insert (a ∪ b) r) + 2*(nbr G (nbr G (insert b r) a) b).card + 1 := by
  have p : a ∉ insert b r := by simp [e,ha]
  have m : nbr G (insert b r) a = insert b (nbr G r a) := by
    unfold nbr
    rw [filter_insert,ite_eq_left t]
  have l : nbr G (nbr G r a) b = nbr G r a ∩ nbr G r b := by
    ext z
    simp only [mem,mem_inter]
    tauto
  have j : b ∉ nbr G r a := fun g => hb (mem.mp g).1
  rw [score_insert p u,score_insert hb v,score_insert hu (u.union v (fun _ _ h => h.symm) t),
    nbr_union,m,card_insert_of_notMem j,nbr_insert G j,ite_eq_left (self v),l]
  have z := card_union_add_card_inter (nbr G r a) (nbr G r b)
  omega

#print axioms contract_count

end Density
end
end SCG.Graph
