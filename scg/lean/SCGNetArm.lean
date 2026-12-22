import SCGNetCut

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]
namespace Net
variable {d : Net L X} {i j : I} {l r : L} {b c : Bool}
def arm (d : Net L X) (l : L) : Set d.Pt :=
  {z | z ∈ d.far l ∨ ∃ h, z = d.mid ⟨l,h⟩}

@[simp] theorem arm_at (d : Net L X) (l : L) (i : I) (x : X i) :
    d.atV i x ∈ d.arm l ↔ i ∈ d.side l := by
  simp [arm,atV,mid,far,home]

@[simp] theorem arm_mid (l : L) (m : d.Mid) :
    d.mid m ∈ d.arm l ↔ d.src m.val ∈ d.side l ∨ m.val = l := by
  constructor
  · rintro (h|⟨g,h⟩)
    · exact .inl h
    exact .inr (congrArg Subtype.val (Sum.inr.inj h))
  · rintro (h|rfl)
    · exact .inl h
    exact Or.inr ⟨_,rfl⟩

@[simp] theorem not_foot (d : Net L X) (l : L) (b : Bool) : (d.foot l b).1 ∉ d.arm l :=
  fun h => d.self _ ((arm_at ..).mp h)

theorem inner (d : Net L X) (l : L) (b : Bool) :
    (d.graph.mate (d.foot l b)).1 ∈ d.arm l := by
  by_cases h : d.thin l
  · rw [neck (d := d) ⟨l,h⟩]
    exact Or.inr ⟨h,rfl⟩
  rw [thick h]
  exact Or.inl (d.toAxis.end_in l)

theorem leaving_arm {q : Dart d.Pt} (h : d.graph.Out (d.arm l)ᶜ q) :
    ∃ b, q = d.foot l b := by
  have x : q.1 ∉ d.arm l := h.1
  have y : (d.graph.mate q).1 ∈ d.arm l := not_not.mp h.2
  rcases y with y|⟨k,y⟩
  · rcases leaving (l := l) (d := d) (q := q) ⟨fun u => x (Or.inl u),not_not.mpr y⟩ with
      ⟨_,u⟩|⟨g,u⟩
    · exact u
    rw [u] at x
    exact (x (Or.inr ⟨g,rfl⟩)).elim
  · let m : d.Mid := ⟨l,k⟩
    obtain ⟨s,eq⟩ : ∃ s, q = d.graph.mate (d.mid m,s) :=
      ⟨(d.graph.mate q).2,(d.graph.flip q).symm.trans (congrArg d.graph.mate (Prod.ext y rfl))⟩
    rcases slot_cases s with rfl|rfl|rfl
    · exact ⟨false,eq.trans (neck_rev m false)⟩
    · exact ⟨true,eq.trans (neck_rev m true)⟩
    rw [eq,bridge] at x
    exact (x (Or.inl (d.toAxis.end_in l))).elim

theorem disjoint (h : d.src l = d.src r) {w : d.Pt} (u : w ∈ d.arm l)
    (v : w ∈ d.arm r) : l = r := by
  rcases w with ⟨⟨i,x⟩⟩|m
  · exact d.fork h ((arm_at ..).mp u) ((arm_at ..).mp v)
  rcases (arm_mid ..).mp u with u|u <;> rcases (arm_mid ..).mp v with v|v
  · exact d.fork h u v
  · rw [v,← h] at u
    exact (d.self _ u).elim
  · rw [u,h] at v
    exact (d.self _ v).elim
  exact u.symm.trans v

theorem nested (h : d.src r = d.src (d.rev l)) (ne : r ≠ d.rev l) :
    d.arm r ⊆ d.arm l := by
  rintro w (m|⟨g,rfl⟩)
  · exact Or.inl ((d.toAxis.proper h ne).1 m)
  · exact Or.inl (show d.src r ∈ d.side l from h.symm ▸ d.toAxis.end_in l)

theorem region (d : Net L X) (i : I) (w : d.Pt) :
    (∃ x, w = d.atV i x) ∨ ∃ l, d.src l = i ∧ w ∈ d.arm l := by
  by_cases e : i = d.home w
  · subst i
    rcases w with ⟨⟨i,x⟩⟩|m
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨m.val,rfl,Or.inr ⟨_,rfl⟩⟩
  obtain ⟨l,a,b⟩ := d.first e
  exact Or.inr ⟨l,a,Or.inl b⟩

/-- Collapse an entire arm into the first of the two ends of its socket. -/
def Faces (d : Net L X) (i : I) (w z : d.Pt) :=
  z = w ∧ (∃ x, w = d.atV i x) ∨ ∃ l, d.src l = i ∧ w ∈ d.arm l ∧ z = (d.foot l false).1

theorem faces_ex (d : Net L X) (i : I) (w : d.Pt) : ∃ x, d.Faces i w (d.atV i x) := by
  rcases d.region i w with ⟨x,rfl⟩|⟨l,rfl,m⟩
  · exact ⟨x,.inl ⟨rfl,x,rfl⟩⟩
  exact ⟨(d.leg l false).1,.inr ⟨l,rfl,m,rfl⟩⟩

def chart (d : Net L X) (i : I) (w : d.Pt) := (d.faces_ex i w).choose

@[simp] theorem chart_at (d : Net L X) (i : I) (x : X i) :
    d.chart i (d.atV i x) = x := by
  rcases (d.faces_ex i (d.atV i x)).choose_spec with ⟨e,_⟩|⟨l,rfl,m,_⟩
  · exact d.at_inj _ e
  exact (d.self _ ((arm_at ..).mp m)).elim

theorem chart_arm {w : d.Pt} (h : w ∈ d.arm l) :
    d.chart (d.src l) w = (d.leg l false).1 := by
  rcases (d.faces_ex (d.src l) w).choose_spec with ⟨_,x,rfl⟩|⟨r,e,m,u⟩
  · exact (d.self _ ((arm_at ..).mp h)).elim
  obtain rfl := disjoint e m h
  exact d.at_inj _ u

#print axioms leaving_arm
#print axioms chart_arm

end Net
end
end SCG.Graph
