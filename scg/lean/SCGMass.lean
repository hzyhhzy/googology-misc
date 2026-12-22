import SCGConnected
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
def mass [Fintype V] (s : Set V) := (univ.filter (· ∈ s)).card

namespace mass
variable [Fintype V] [Fintype W] {s t : Set V} {u : Set W}

theorem subtype (s : Set V) : Fintype.card s = mass s := Fintype.card_subtype _

@[simp] theorem all : mass (Set.univ : Set V) = Fintype.card V := by simp [mass]
@[simp] theorem none : mass (∅ : Set V) = 0 := by simp [mass]
@[simp] theorem single (v : V) : mass {v} = 1 := by rw [← subtype]; simp

theorem mono (h : s ⊆ t) : mass s ≤ mass t :=
  card_le_card fun _ m => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp m).2⟩

theorem union (s t : Set V) : mass (s ∪ t) ≤ mass s + mass t := by
  refine le_trans ?_ (card_union_le (univ.filter (· ∈ s)) (univ.filter (· ∈ t)))
  apply card_le_card
  intro x m
  simpa using m

theorem compl (s : Set V) : mass s + mass sᶜ = Fintype.card V :=
by
  have e := card_filter_add_card_filter_not (s := univ) (· ∈ s)
  refine Eq.trans ?_ e
  unfold mass
  congr 2
  all_goals first | apply Subsingleton.elim | ext; simp

theorem finite (m : Finset V) (h : ∀ x ∈ s, x ∈ m) : mass s ≤ m.card :=
  card_le_card fun _ w => h _ (mem_filter.mp w).2

theorem small (h : s.Subsingleton) : mass s ≤ 1 := by
  apply card_le_one.mpr
  exact fun _ a _ b => h (mem_filter.mp a).2 (mem_filter.mp b).2

theorem inject (f : V → W) (h : Set.InjOn f s) (k : Set.MapsTo f s u) :
    mass s ≤ mass u := by
  apply card_le_card_of_injOn f
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _, k (mem_filter.mp h).2⟩
  exact fun _ a _ b => h (mem_filter.mp a).2 (mem_filter.mp b).2

theorem lift (f : V → W) (h : Function.Injective f) (k : ∀ v, f v ∈ u) :
    Fintype.card V ≤ mass u :=
  (all (V := V)).symm.le.trans (inject f h.injOn (fun _ _ => k _))

theorem pull (f : V → W) (h : Function.Injective f) (u : Set W) :
    mass (f ⁻¹' u) ≤ mass u :=
  inject f h.injOn (fun _ k => k)

theorem witness (h : mass s < mass t) : ∃ x ∈ t, x ∉ s := by
  by_contra! bad
  exact not_le.mpr h (mono (fun x m => bad x m))

theorem nonzero (h : s.Nonempty) : 0 < mass s := by
  obtain ⟨v,m⟩ := h
  exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,m⟩⟩

theorem pair {n : ℕ} (h : 2*n < Fintype.card V)
    (p : mass sᶜ ≤ n) (q : mass tᶜ ≤ n) : ∃ i, i ∈ s ∧ i ∈ t := by
  by_contra! empty
  have b := mono (s := s) (t := tᶜ) (fun i hi => empty i hi)
  have eq := compl s
  omega

theorem cover {I : Type} [Fintype I] (f : I → Set V) {r : ℕ}
    (l : ∀ i, mass (f i) ≤ r) (h : ∀ x ∈ s, ∃ i, x ∈ f i) :
    mass s ≤ Fintype.card I * r := by
  let g := fun i => univ.filter (· ∈ f i)
  have a : mass s ≤ (univ.biUnion g).card := by
    apply finite
    intro x k
    obtain ⟨i,u⟩ := h x k
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  exact a.trans (card_biUnion_le_card_mul univ g r (fun i _ => l i))

#print axioms cover
end mass

end
end SCG.Graph
