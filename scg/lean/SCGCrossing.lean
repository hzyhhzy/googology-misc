import SCGFlux

/-! Pulling a cut back to the source. Equal widths force a bijection
at the cut, while an empty preimage forces matched pairs of crossing darts. -/
namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W} {f : V → W}

abbrev Crossing (G : Graph V) (s : Set V) := {p : Dart V // G.Out s p}

theorem crossing_card (G : Graph V) (s : Set V) :
    Fintype.card (G.Crossing s) = G.width s := Fintype.card_subtype _

namespace Routing
variable {s : Set W} {p : Dart V} {q r : Dart W}

omit [Fintype V] in
theorem across_exists (a : Routing G H f) (hp : G.Out (f ⁻¹' s) p) :
    ∃ q, H.Out s q ∧ a.arc q p := by
  have h := a.flux s p
  rw [bit_true (show f p.1 ∈ s from hp.1),
      bit_false (show f (G.mate p).1 ∉ s from hp.2)] at h
  have u : 0 < (a.across s p).card := by omega
  obtain ⟨q,k⟩ := card_pos.mp u
  exact ⟨q,mem_across.mp k⟩

def pull (a : Routing G H f) (s : Set W) (p : G.Crossing (f ⁻¹' s)) : H.Crossing s :=
  ⟨(a.across_exists p.property).choose,(a.across_exists p.property).choose_spec.1⟩

omit [Fintype V] in
theorem pull_arc (a : Routing G H f) (s : Set W) (p : G.Crossing (f ⁻¹' s)) :
    a.arc (a.pull s p).val p.val := (a.across_exists p.property).choose_spec.2

omit [Fintype V] in
theorem pull_inj (a : Routing G H f) (s : Set W) : Function.Injective (a.pull s) := by
  intro p q h
  have u := a.pull_arc s p
  rw [h] at u
  exact Subtype.ext (a.unique u (a.pull_arc s q))

theorem width_le (a : Routing G H f) (s : Set W) :
    G.width (f ⁻¹' s) ≤ H.width s := by
  rw [← crossing_card,← crossing_card]
  exact Fintype.card_le_of_injective _ (a.pull_inj s)

theorem full (a : Routing G H f) (h : H.width s ≤ G.width (f ⁻¹' s)) :
    Function.Surjective (a.pull s) := by
  have eq := (a.width_le s).antisymm h
  rw [← crossing_card,← crossing_card] at eq
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨a.pull_inj s,eq⟩).2

theorem full_arc (a : Routing G H f) (h : H.width s ≤ G.width (f ⁻¹' s))
    (hq : H.Out s q) (k : a.arc q p) :
    ∃ hp : G.Out (f ⁻¹' s) p, (a.pull s ⟨p,hp⟩).val = q := by
  obtain ⟨⟨x,hx⟩,e⟩ := a.full h ⟨q,hq⟩
  have u := a.pull_arc s ⟨x,hx⟩
  rw [e] at u
  obtain rfl : x = p := a.unique u k
  exact ⟨hx,congrArg Subtype.val e⟩

theorem full_distinct (a : Routing G H f) (h : H.width s ≤ G.width (f ⁻¹' s))
    (hq : H.Out s q) (hr : H.Out s r) (k : a.arc q p) (m : a.arc r p) : q = r := by
  obtain ⟨_,l⟩ := a.full_arc h hq k
  obtain ⟨_,u⟩ := a.full_arc h hr m
  exact l.symm.trans u

theorem full_out (a : Routing G H f) (h : H.width s ≤ G.width (f ⁻¹' s))
    (hp : G.Out (f ⁻¹' s) p) : ∃! q, H.Out s q ∧ a.arc q p := by
  obtain ⟨r,u,v⟩ := a.across_exists hp
  exact ⟨r,⟨u,v⟩,fun q m => a.full_distinct h m.1 u m.2 v⟩

omit [Fintype V] in
theorem balanced (a : Routing G H f) (h : f ⁻¹' s = ∅) (p : Dart V) :
    (a.across s p).card = (a.across s (G.mate p)).card := by
  have l (v : V) : f v ∉ s := by
    change v ∉ f ⁻¹' s
    simp [h]
  have m := a.flux s p
  rw [bit_false (l _), bit_false (l _)] at m
  omega

omit [Fintype V] in
theorem empty_turn (a : Routing G H f) (h : f ⁻¹' s = ∅)
    (hq : H.Out s q) (k : a.arc q p) : ∃ r, H.Out s r ∧ a.arc r (G.mate p) := by
  have t : 0 < (a.across s p).card := card_pos.mpr ⟨q,mem_across.mpr ⟨hq,k⟩⟩
  rw [a.balanced h] at t
  obtain ⟨r,l⟩ := card_pos.mp t
  exact ⟨r,mem_across.mp l⟩

omit [Fintype V] in
theorem across_disjoint (a : Routing G H f) {x y : Dart V} (ne : x ≠ y) (s : Set W) :
    Disjoint (a.across s x) (a.across s y) := by
  exact disjoint_left.mpr fun _ l r => ne (a.unique (mem_across.mp l).2 (mem_across.mp r).2)

omit [Fintype V] in
theorem empty_count (a : Routing G H f) (h : f ⁻¹' s = ∅) (u : G.Used p) :
    2 * (a.across s p).card ≤ H.width s := by
  have m : a.across s p ∪ a.across s (G.mate p) ⊆ H.rim s :=
    union_subset (filter_subset ..) (filter_subset ..)
  have l := card_le_card m
  rw [card_union_of_disjoint (a.across_disjoint (Ne.symm u) s),← a.balanced h] at l
  rw [Nat.two_mul]
  exact l

omit [Fintype V] in
theorem empty_distinct (a : Routing G H f) (h : f ⁻¹' s = ∅) (n : H.width s ≤ 3)
    (hq : H.Out s q) (hr : H.Out s r) (k : a.arc q p) (m : a.arc r p) : q = r := by
  have l := (a.empty_count h (a.used k).2).trans n
  have b : (a.across s p).card ≤ 1 := by omega
  exact card_le_one_iff.mp b (mem_across.mpr ⟨hq,k⟩) (mem_across.mpr ⟨hr,m⟩)

end Routing
#print axioms Routing.width_le
#print axioms Routing.empty_distinct
#print axioms Routing.full_out
end
end SCG.Graph
