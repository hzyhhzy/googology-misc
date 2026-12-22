import SCGNetTorso

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]
namespace Net
variable {d : Net L X} {i j : I} {l r : L} {b c : Bool}
variable {q : Dart d.Pt} {s : Set d.Pt}

def Touch (d : Net L X) (l : L) (q : Dart d.Pt) :=
  q.1 ∈ d.arm l ∨ (d.graph.mate q).1 ∈ d.arm l

@[simp] theorem touch_mate (l : L) (q : Dart d.Pt) :
    d.Touch l (d.graph.mate q) ↔ d.Touch l q := by simp [Touch,or_comm]

theorem Touch.inside (u : d.Touch r q) (h : d.src r = d.src (d.rev l)) (ne : r ≠ d.rev l) :
    d.Touch l q := Or.imp (fun e => nested h ne e) (fun e => nested h ne e) u

theorem Touch.same (h : d.src l = d.src r) (u : d.Touch l q) (v : d.Touch r q) :
    l = r := by
  have half {t : Dart d.Pt} (a : t.1 ∈ d.arm l) (b : (d.graph.mate t).1 ∈ d.arm r) :
      l = r := by
    by_cases k : t.1 ∈ d.arm r
    · exact disjoint h a k
    obtain ⟨c,e⟩ := leaving_arm (q := t) (d := d) (l := r) ⟨k,not_not.mpr b⟩
    rw [e] at a
    exact (d.self _ (h.symm ▸ (arm_at ..).mp a)).elim
  rcases u with a|a <;> rcases v with b|b
  · exact disjoint h a b
  · exact half a b
  · exact half a (by rwa [flip_flip])
  exact disjoint h a b

theorem second (d : Net L X) (l : L) (s : Set d.Pt) (b : Bool)
    (hx : (d.foot l b).1 ∈ s) (hy : (d.foot l (!b)).1 ∉ s) :
    ∃ p, (d.part (d.src l)).Out (d.atV (d.src l) ⁻¹' s) p ∧
      ∀ c, d.atD (d.src l) p ≠ d.foot l c := by
  have w := (d.linked (d.src l)).side (s := d.atV (d.src l) ⁻¹' s)
    (x := (d.leg l b).1) (y := (d.leg l (!b)).1) hx hy
  by_contra! no
  have sub : (d.part (d.src l)).rim (d.atV (d.src l) ⁻¹' s) ⊆ Finset.univ.image (d.leg l) := by
    intro p hp
    obtain ⟨c,e⟩ := no p (mem_rim.mp hp)
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,(d.dart_inj _ e).symm⟩
  have z := w.trans ((Finset.card_le_card sub).trans Finset.card_image_le)
  simp at z

theorem same_colour (none : ¬ ∃ q, d.graph.Out s q ∧ d.Touch l q) (b : Bool) :
    (d.foot l b).1 ∈ s ↔ (d.graph.mate (d.foot l b)).1 ∈ s := by
  have u : d.Touch l (d.foot l b) := Or.inr (d.inner _ _)
  exact ⟨fun a => by_contradiction fun k => none ⟨_,⟨a,k⟩,u⟩,
    fun a => by_contradiction fun k =>
      none ⟨_,⟨a,by rwa [flip_flip]⟩,(touch_mate ..).mpr u⟩⟩

/-- A cut separating the two ends of a deleted edge has a witness
on a connecting edge or inside the corresponding arm. -/
theorem split_side [Fintype I] (d : Net L X) (s : Set d.Pt) (l : L) (b : Bool)
    (hx : (d.foot l b).1 ∈ s) (hy : (d.foot l (!b)).1 ∉ s) :
    ∃ q, d.graph.Out s q ∧ d.Touch l q := by
  by_contra none
  have x := (same_colour none b).mp hx
  have y := mt (same_colour none (!b)).mpr hy
  by_cases h : d.thin l
  · rw [neck (d := d) ⟨l,h⟩] at x y
    exact y x
  rw [thick h] at x y
  obtain ⟨p,e,other⟩ := d.second (d.rev l) s b x y
  have px : (d.atD (d.src (d.rev l)) p).1 ∈ s := e.1
  have py : (d.atD (d.src (d.rev l)) ((d.part _).mate p)).1 ∉ s := e.2
  rcases d.by_core _ p with g|⟨r,c,f⟩
  · exact none ⟨_,⟨px,by rwa [original g]⟩,Or.inl (Or.inl (d.toAxis.end_in l))⟩
  have u : d.src r = d.src (d.rev l) :=
    congrArg (fun z : Dart d.Pt => d.home z.1) f.symm
  have ne : r ≠ d.rev l := by
    rintro rfl
    exact other _ f
  rw [f] at px
  rw [age f] at py
  obtain ⟨q,z,v⟩ := split_side d s r c px py
  exact none ⟨q,z,v.inside u ne⟩
termination_by d.toAxis.size l
decreasing_by exact Axis.shorter u ne

#print axioms split_side

end Net
end
end SCG.Graph
