import SCGFront
import SCGMass

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I L : Type} [Fintype I] {d : Axis I L} {l r : L} {i j : I}
namespace Axis

omit [Fintype I] in
theorem joined_side {u : Set I} (c : Joined d.Adj u) (e : d.src (d.rev l) ∈ u) :
    Joined d.Adj (u ∩ d.side l) := by
  have h : d.src (d.rev l) ∈ u ∩ d.side l := ⟨e,d.end_in _⟩
  have spread (P : I → Prop) (step : ∀ x ∈ u ∩ d.side l, ∀ y ∈ u ∩ d.side l, d.Adj x y → P x → P y)
      (start : P (d.src (d.rev l))) : ∀ x ∈ u ∩ d.side l, P x := by
    intro x m
    refine c.go (fun y => y ∈ d.side l → P y) ?_ _ e (fun _ => start) _ m.1 m.2
    rintro i a j b ⟨r,rfl,rfl⟩ z g
    by_cases w : d.src r ∈ d.side l
    · exact step _ ⟨a,w⟩ _ ⟨b,g⟩ ⟨r,rfl,rfl⟩ (z w)
    obtain rfl := d.cut w g
    exact start
  refine ⟨⟨_,h⟩,?_⟩
  intro P step x m a
  refine spread P step ?_
  by_contra bad
  exact spread (fun y => ¬P y) (fun _ u _ v l b t => b (step _ v _ u l.symm t))
    bad x m a

theorem region_induction (P : Set I → Prop) (base : ∀ i, P {i})
    (step : ∀ (l : L) (u v : Set I), Joined d.Adj u → Joined d.Adj v →
      d.src l ∈ u → d.src (d.rev l) ∈ v → Disjoint u v → P u → P v → P (u ∪ v))
    (t : Set I) (c : Joined d.Adj t) : P t := by
  by_cases k : t.Subsingleton
  · obtain ⟨i,m⟩ := c.some
    have e : t = {i} := by
      ext j; exact ⟨fun h => k h m,fun h => (show j = i from h).symm ▸ m⟩
    rw [e]; exact base i
  obtain ⟨i,x,j,y,n⟩ := Set.not_subsingleton_iff.mp k
  obtain ⟨l,rfl,b⟩ := d.first n
  have g := (exit c x y (d.self l) b).2
  let u := t ∩ (d.side l)ᶜ
  let v := t ∩ d.side l
  have eq : t = u ∪ v := by ext; simp [u,v,← and_or_left]; grind
  have left : Joined d.Adj u := by
    have f : d.side (d.rev l) = (d.side l)ᶜ := Set.ext (d.flip l)
    unfold u
    rw [← f]
    exact joined_side (l := d.rev l) c (by rwa [rev_rev])
  have right : Joined d.Adj v := joined_side c g
  have smaller (s : Set I) (sub : s ⊆ t) (w : I) (m : w ∈ t) (p : w ∉ s) :
      mass s < mass t := by
    apply card_lt_card
    exact ⟨fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩,
      fun bad => p (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ _,m⟩))).2⟩
  have a := smaller u Set.inter_subset_left j y (fun h => h.2 b)
  have r := smaller v Set.inter_subset_left _ x (fun h => d.self l h.2)
  suffices P (u ∪ v) by rwa [← eq] at this
  exact step l u v left right ⟨x,d.self _⟩ ⟨g,d.end_in _⟩
    (Set.disjoint_left.mpr (fun _ h t => h.2 t.2))
    (region_induction P base step u left) (region_induction P base step v right)
termination_by mass t
decreasing_by all_goals assumption

#print axioms region_induction
end Axis

end
end SCG.Graph
