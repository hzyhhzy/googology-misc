import SCGLift

/-! Uncrossing two cuts, and pulling complete torso cuts into the full graph. -/
namespace SCG.Graph
open Finset
open scoped Classical
noncomputable section
variable {V W X : Type} {G : Graph V} {H : Graph W} {K : Graph X} {π : W → X}

theorem sum_mono {f g : V → ℕ} (s : Finset V) (h : ∀ v, f v ≤ g v) :
    ∑ v ∈ s, f v ≤ ∑ v ∈ s, g v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s hv ih =>
    rw [sum_insert hv,sum_insert hv]
    exact Nat.add_le_add (h _) ih

theorem submodular [Fintype V] (G : Graph V) (s t : Set V) :
    G.width (s ∩ t) + G.width (s ∪ t) ≤ G.width s + G.width t := by
  simp only [width,rim,card_filter,← sum_add_distrib]
  apply sum_mono
  intro p
  by_cases a : p.1 ∈ s <;> by_cases b : p.1 ∈ t <;> by_cases c : (G.mate p).1 ∈ s <;>
    by_cases d : (G.mate p).1 ∈ t <;> simp [Out,a,b,c,d]

theorem uncross [Fintype V] (G : Graph V) (s t : Set V) :
    G.width (s ∩ t) + G.width (sᶜ ∩ tᶜ) ≤ G.width s + G.width t := by
  rw [← Set.compl_union,width_compl]
  exact G.submodular _ _

theorem linked_of_sides [Fintype V] {k : ℕ} {t : Set V} (h : G.width t ≤ k)
    (ht : t.Nonempty) (hu : tᶜ.Nonempty)
    (l : ∀ s : Set V, s ⊆ t → s.Nonempty → k ≤ G.width s)
    (r : ∀ s : Set V, s ⊆ tᶜ → s.Nonempty → k ≤ G.width s) : G.Linked k := by
  intro s w
  by_contra! bad
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := hu
  have aux (u : Set V) (uw : G.width u < k) (x : V) (hx : x ∈ u)
      (xt : x ∈ t) (y : V) (hy : y ∉ u) (yt : y ∈ tᶜ) : False := by
    have d := G.uncross u t
    have m := l _ Set.inter_subset_right ⟨x,hx,xt⟩
    have n := r (uᶜ ∩ tᶜ) Set.inter_subset_right ⟨y,hy,yt⟩
    omega
  by_cases u : a ∈ s
  · by_cases v : b ∈ s
    · obtain ⟨z,hz⟩ := bad.2
      by_cases t' : z ∈ t
      · exact aux sᶜ (by simpa) z hz t' b (not_not.mpr v) hb
      exact aux s w a u ha z hz t'
    exact aux s w a u ha b v hb
  · by_cases v : b ∈ s
    · exact aux sᶜ (by simpa) a u ha b (not_not.mpr v) hb
    obtain ⟨z,hz⟩ := bad.1
    by_cases t' : z ∈ t
    · exact aux s w z hz t' b v hb
    exact aux sᶜ (by simpa) a u ha z (not_not.mpr hz) t'

namespace Torso

def Complete (t : Torso H K π) : Prop := ∀ p, K.Used p → ∃ q, t.wire q p

theorem Complete.width_le [Fintype W] [Fintype X] {t : Torso H K π}
    (h : t.Complete) (s : Set X) : K.width s ≤ H.width (π ⁻¹' s) := by
  choose f hf using fun p : K.Crossing s => h p.val p.property.used
  have c (p : K.Crossing s) : H.Out (π ⁻¹' s) (f p) := by
    have u : π (f p).1 = p.val.1 := (t.out (hf p)).1
    have v : π (H.mate (f p)).1 = (K.mate p.val).1 := (t.out (t.reverse (hf p))).1
    exact ⟨show π (f p).1 ∈ s by rw [u]; exact p.property.1,
      show π (H.mate (f p)).1 ∉ s by rw [v]; exact p.property.2⟩
  rw [← crossing_card,← crossing_card]
  refine Fintype.card_le_of_injective (fun p => ⟨f p,c p⟩) ?_
  intro p q e
  have k : f p = f q := congrArg Subtype.val e
  have a := hf p
  rw [k] at a
  exact Subtype.ext (t.same a (hf q))

theorem Complete.side [Fintype W] [Fintype X] {t : Torso H K π} {k : ℕ}
    (h : t.Complete) (l : K.Linked k)
    {s : Set W} {z : X} (ext : ∀ w ∈ s, π w ≠ z)
    (uni : ∀ w ∈ s, ∀ v, π v = π w → v = w)
    (ne : s.Nonempty) : k ≤ H.width s := by
  have eq : π ⁻¹' (π '' s) = s := by
    ext v
    exact ⟨fun ⟨w,hw,e⟩ => (uni w hw v e.symm).symm ▸ hw, fun hv => ⟨v,hv,rfl⟩⟩
  obtain ⟨w,hw⟩ := ne
  have m : z ∉ π '' s := fun ⟨v,hv,e⟩ => ext v hv e
  have r := h.width_le (π '' s)
  rw [eq] at r
  exact (l.side (Set.mem_image_of_mem π hw) m).trans r

end Torso
#print axioms linked_of_sides
#print axioms Torso.Complete.side
end
end SCG.Graph
