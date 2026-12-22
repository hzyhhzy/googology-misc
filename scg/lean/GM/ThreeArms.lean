import GM.NoTwo

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
def tri {α : Type} (a b c : α) (i : Slot) := if i = 0 then a else if i = 1 then b else c

theorem tri_inj {α : Type} {a b c : α} (u : a ≠ b) (l : a ≠ c) (d : b ≠ c) :
    Function.Injective (tri a b c) := by
  intro i j
  rcases slot_cases i with rfl|rfl|rfl <;> rcases slot_cases j with rfl|rfl|rfl <;>
    first | exact fun _ => rfl | exact fun h => (u h).elim | exact fun h => (u h.symm).elim |
      exact fun h => (l h).elim | exact fun h => (l h.symm).elim |
      exact fun h => (d h).elim | exact fun h => (d h.symm).elim

omit [Fintype V] in
theorem tri_disj (l : Disjoint A B) (u : Disjoint A C) (t : Disjoint B C) :
    Pairwise (fun i j => Disjoint (tri A B C i) (tri A B C j)) := by
  intro i j h
  rcases slot_cases i with rfl|rfl|rfl <;> rcases slot_cases j with rfl|rfl|rfl <;>
    first | exact (h rfl).elim | exact l | exact l.symm | exact u | exact u.symm |
      exact t | exact t.symm

omit [Fintype V] in
theorem number {f : Slot → V} (m : ∀ i, G.Adj v (f i)) (d : Function.Injective f) :
    ∃ u : Spin, ∀ i, N G v (u i) = f i := by
  choose p h using m
  have l : Function.Injective p := fun i j e =>
    d ((h i).symm.trans ((congrArg (N G v) e).trans (h j)))
  exact ⟨Equiv.ofBijective _ ⟨l,Finite.surjective_of_injective l⟩,h⟩

omit [Fintype V] in
theorem realize (f l : Slot → V) (M : Slot → Set V)
    (a : ∀ i, G.Adj v (f i)) (b : ∀ i, G.Adj r (l i))
    (i : Function.Injective f) (j : Function.Injective l)
    (t : ∀ k, Arm G v r (f k) (l k) (M k))
    (d : Pairwise (fun x y => Disjoint (M x) (M y))) :
    ∃ σ, paths G v r σ ∧ ∀ k, ∃ w, N G v w = f k ∧ N G r (σ w) = l k := by
  obtain ⟨p,h⟩ := number a i
  obtain ⟨q,e⟩ := number b j
  refine ⟨p.symm.trans q,⟨fun i => M (p.symm i),?_,?_⟩,fun k => ⟨p k,h k,?_⟩⟩
  · intro k
    have c := t (p.symm k)
    rwa [← h,← e,p.apply_symm_apply] at c
  · exact fun _ _ n => d (p.symm.injective.ne n)
  simp only [Equiv.trans_apply,p.symm_apply_apply,e]

theorem crossed {B' C' : Set V} (g : Sound G)
    (a₁ : G.Adj v a) (a₂ : G.Adj v b) (a₃ : G.Adj v c)
    (b₁ : G.Adj r x) (b₂ : G.Adj r y) (b₃ : G.Adj r z)
    (u : Arm G v r a x A) (u₂ : Arm G v r b y B) (u₃ : Arm G v r c z C)
    (w₂ : Arm G v r b z B') (w₃ : Arm G v r c y C')
    (aB : Disjoint A B) (aC : Disjoint A C) (bc : Disjoint B C)
    (aB' : Disjoint A B') (aC' : Disjoint A C') (bc' : Disjoint B' C')
    (v₁ : a ≠ b) (v₂ : a ≠ c) (v₃ : b ≠ c) (r₁ : x ≠ y) (r₂ : x ≠ z) (r₃ : y ≠ z) :
    both G v r := by
  have f (k) : G.Adj v (tri a b c k) := by
    rcases slot_cases k with rfl|rfl|rfl
    · exact a₁
    · exact a₂
    exact a₃
  have h (k) : G.Adj r (tri x y z k) := by
    rcases slot_cases k with rfl|rfl|rfl
    · exact b₁
    · exact b₂
    exact b₃
  have h' (k) : G.Adj r (tri x z y k) := by
    rcases slot_cases k with rfl|rfl|rfl
    · exact b₁
    · exact b₃
    exact b₂
  have p (k) : Arm G v r (tri a b c k) (tri x y z k) (tri A B C k) := by
    rcases slot_cases k with rfl|rfl|rfl
    · exact u
    · exact u₂
    exact u₃
  have q (k) : Arm G v r (tri a b c k) (tri x z y k) (tri A B' C' k) := by
    rcases slot_cases k with rfl|rfl|rfl
    · exact u
    · exact w₂
    exact w₃
  obtain ⟨σ,l,t⟩ := realize _ _ _ f h (tri_inj v₁ v₂ v₃) (tri_inj r₁ r₂ r₃) p (tri_disj aB aC bc)
  obtain ⟨τ,m,s⟩ := realize _ _ _ f h' (tri_inj v₁ v₂ v₃) (tri_inj r₂ r₁ r₃.symm) q
    (tri_disj aB' aC' bc')
  refine ⟨σ,τ,l,m,?_,?_⟩
  · obtain ⟨i,d,e⟩ := t 0
    obtain ⟨j,d',e'⟩ := s 0
    obtain rfl := g.inj v (d.trans d'.symm)
    exact ⟨i,g.inj r (e.trans e'.symm)⟩
  obtain ⟨i,d,e⟩ := t 1
  obtain ⟨j,d',e'⟩ := s 1
  obtain rfl := g.inj v (d.trans d'.symm)
  exact ⟨i,fun m => r₃ (e.symm.trans ((congrArg (N G r) m).trans e'))⟩

#print axioms crossed

end Cubic

end
end SCG.GMT
