import SCGNet

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]
namespace Net
variable {d : Net L X} {i j : I} {l r : L} {b c : Bool}
instance (d : Net L X) [Fintype L] : Fintype d.Mid := Fintype.ofFinite _

theorem original {p : Dart (X i)} (u : d.Free (d.atD i p)) :
    d.graph.mate (d.atD i p) = d.atD i ((d.part i).mate p) := swap_free u

theorem thick (h : ¬d.thin l) (b : Bool) :
    d.graph.mate (d.foot l b) = d.foot (d.rev l) b :=
  (d.swap_foot l b).trans (dif_neg h)
theorem neck (m : d.Mid) (b : Bool) :
    d.graph.mate (d.foot m.val b) = (d.mid m,stub b) :=
  (d.swap_foot m.val b).trans (dif_pos m.property)
theorem bridge (m : d.Mid) :
    d.graph.mate (d.mid m,2) = (d.mid (d.mateMid m),2) := swap_mid m 2

theorem neck_rev (m : d.Mid) (b : Bool) :
    d.graph.mate (d.mid m,stub b) = d.foot m.val b :=
  (congrArg d.graph.mate (neck m b).symm).trans (d.graph.flip _)

theorem by_core (d : Net L X) (i : I) (p : Dart (X i)) :
    d.Free (d.atD i p) ∨ ∃ l b, d.atD i p = d.foot l b := by
  by_cases h : d.Free (d.atD i p)
  · exact Or.inl h
  unfold Free at h
  push Not at h
  exact Or.inr h

@[elab_as_elim] theorem classify {P : Dart d.Pt → Prop} (q : Dart d.Pt)
    (std : ∀ i p, d.Free (d.atD i p) → P (d.atD i p))
    (two : ∀ l b, ¬d.thin l → P (d.foot l b))
    (one : ∀ (m : d.Mid) b, P (d.foot m.val b))
    (back : ∀ (m : d.Mid) b, P (d.mid m,stub b))
    (cross : ∀ m, P (d.mid m,2)) : P q := by
  rcases q with ⟨⟨⟨i,x⟩⟩|m,k⟩
  · change P (d.atD i (x,k))
    rcases d.by_core i (x,k) with u|⟨l,b,e⟩
    · exact std i _ u
    rw [e]
    by_cases h : d.thin l
    · exact one ⟨l,h⟩ b
    exact two l b h
  · rcases slot_cases k with rfl|rfl|rfl
    · exact back m false
    · exact back m true
    exact cross m

theorem full (d : Net L X) : d.graph.Full := by
  intro q
  induction q using classify with
  | std i p u =>
    rw [original u]
    exact fun e => d.reg _ _ (d.at_inj _ e)
  | two l b h =>
    rw [thick h]
    exact fun e => d.toAxis.apart l (congrArg d.home e)
  | one m b =>
    rw [neck]
    exact fun e => by cases e
  | back m b =>
    rw [neck_rev]
    exact fun e => by cases e
  | cross m =>
    rw [bridge]
    exact fun e => d.toAxis.apart m.val (congrArg d.home e)

def far (d : Net L X) (l : L) : Set d.Pt := d.home ⁻¹' d.side l

@[simp] theorem far_at (d : Net L X) (l : L) (i : I) (x : X i) :
    d.atV i x ∈ d.far l ↔ i ∈ d.side l := Iff.rfl

@[simp] theorem far_mid (l : L) (m : d.Mid) : d.mid m ∈ d.far l ↔ d.src m.val ∈ d.side l :=
  Iff.rfl

theorem leaving {q : Dart d.Pt} (h : d.graph.Out (d.far l)ᶜ q) :
    (¬d.thin l ∧ ∃ b, q = d.foot l b) ∨ (∃ g : d.thin l, q = (d.mid ⟨l,g⟩,2)) := by
  have a : d.home q.1 ∉ d.side l := h.1
  have z : d.home (d.graph.mate q).1 ∈ d.side l := not_not.mp h.2
  clear h
  induction q using classify with
  | std i p u =>
    rw [original u] at z
    exact (a z).elim
  | two r b k =>
    rw [thick k] at z
    have eq := d.cut (l := l) (r := r) a z
    subst r
    exact .inl ⟨k,b,rfl⟩
  | one m b =>
    rw [neck] at z
    exact (a z).elim
  | back m b =>
    rw [neck_rev] at z
    exact (a z).elim
  | cross m =>
    rw [bridge] at z
    have eq := d.cut (l := l) (r := m.val) a z
    subst l
    exact Or.inr ⟨m.property,rfl⟩

theorem bridge_out (m : d.Mid) : d.graph.Out (d.far m.val)ᶜ (d.mid m,2) := by
  refine ⟨d.self _,?_⟩
  rw [bridge]
  exact not_not.mpr (d.toAxis.end_in _)

theorem two_out (h : ¬d.thin l) (b : Bool) : d.graph.Out (d.far l)ᶜ (d.foot l b) := by
  refine ⟨d.self _,?_⟩
  rw [thick h]
  exact not_not.mpr (d.toAxis.end_in _)

variable [Fintype I] [Fintype L]

theorem narrow (h : d.thin l) : d.graph.width (d.far l)ᶜ ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro p q hp hq
  obtain ⟨_,ep⟩ := (leaving (mem_rim.mp hp)).resolve_left (fun z => z.1 h)
  obtain ⟨_,eq⟩ := (leaving (mem_rim.mp hq)).resolve_left (fun z => z.1 h)
  exact ep.trans eq.symm

theorem small (d : Net L X) (l : L) : d.graph.width (d.far l)ᶜ ≤ 2 := by
  by_cases h : d.thin l
  · exact (narrow h).trans (by decide)
  have sub : d.graph.rim (d.far l)ᶜ ⊆ Finset.univ.image (d.foot l) := by
    intro p hp
    obtain ⟨_,b,e⟩ := (leaving (mem_rim.mp hp)).resolve_right (fun z => h z.choose)
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ b,e.symm⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

#print axioms full
#print axioms small

end Net
end
end SCG.Graph
