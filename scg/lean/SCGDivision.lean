import SCGCellBond

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable [Fintype V] {σ : V → I}

/-- The irreducible partition of the inside of a nontrivial shore. -/
structure Division (G : Graph V) [Fintype V] (s : Set V) (σ : V → I) : Prop where
  whole : Joined G.Adj Set.univ
  parent : G.Shore s
  inner : ¬s.Subsingleton
  branch : ∀ i, G.Shore (zoneOf s σ i)
  proper : ∀ i, ¬s ⊆ zoneOf s σ i
  minimal : G.Reduced s σ

theorem exists_division (a : Joined G.Adj Set.univ) (j : G.Shore s) (l : ¬s.Subsingleton) :
    ∃ n, ∃ τ : V → Fin n, G.Division s τ := by
  obtain ⟨σ,k,h⟩ := exists_reduced j l
  let B := σ '' s
  let e := Fintype.equivFin B
  obtain ⟨y,hy⟩ := j.joined.some
  let f : V → B := fun x => if w : x ∈ s then ⟨σ x,x,w,rfl⟩ else ⟨σ y,y,hy,rfl⟩
  let τ := fun x => e (f x)
  have q {x} (hx : x ∈ s) : (f x).val = σ x := by simp [f,hx]
  have eq {x y} (hx : x ∈ s) (hy : y ∈ s) : τ x = τ y ↔ σ x = σ y := by
    show e (f x) = e (f y) ↔ σ x = σ y
    rw [Equiv.apply_eq_iff_eq,Subtype.ext_iff,q hx,q hy]
  have good (i) : G.Shore (zoneOf s τ i) ∧ ¬s ⊆ zoneOf s τ i := by
    obtain ⟨x,hx,r⟩ := (e.symm i).property
    have c : τ x = i := by
      show e (f x) = i
      exact (congrArg e (Subtype.ext ((q hx).trans r))).trans (e.apply_symm_apply i)
    have v : zoneOf s τ i = zoneOf s σ (σ x) := by
      rw [← c]
      ext z
      exact ⟨fun w => ⟨w.1,(eq w.1 hx).mp w.2⟩,fun w => ⟨w.1,(eq w.1 hx).mpr w.2⟩⟩
    rw [v]
    exact k x hx
  refine ⟨_,τ,a,j,l,fun i => (good i).1,fun i => (good i).2,?_⟩
  intro t b c d m x hx y hy
  apply (eq (b hx) (b hy)).mpr
  exact h t b c d (fun _ _ u v k => m u v ((eq u v).mpr k)) x hx y hy

def capTag (s : Set V) (σ : V → I) (x : V) : Option I := if x ∈ s then some (σ x) else none

omit [Fintype V] in
@[simp] theorem cap_none :
    areaOf (capTag s σ) none = sᶜ := by
  ext x
  by_cases h : x ∈ s <;> simp [areaOf,capTag,h]

omit [Fintype V] in
@[simp] theorem cap_some (i) :
    areaOf (capTag s σ) (some i) = zoneOf s σ i := by
  ext x
  by_cases h : x ∈ s <;> simp [areaOf,capTag,h,zoneOf]

namespace Division
variable (h : G.Division s σ)
include h

theorem isolate_in (k : Solid (capTag s σ) t) (p : t ⊆ s)
    (a : Joined G.Adj t) (b : Joined G.Adj tᶜ) (d : G.width t ≤ 3) :
    ∃ i, t = areaOf (capTag s σ) i ∨ tᶜ = areaOf (capTag s σ) i := by
  by_cases q : s ⊆ t
  · exact ⟨none,Or.inr (by rw [cap_none,Set.Subset.antisymm q p])⟩
  have r : Whole s σ t := by
    intro x y m n e u
    exact k.shift u (by simp [capTag,m,n,e])
  obtain ⟨x,hx⟩ := a.some
  refine ⟨some (σ x),Or.inl ?_⟩
  rw [cap_some]
  ext y
  exact ⟨fun m => ⟨p m,h.minimal t p q ⟨a,b.some,fun _ => b,d⟩ r y m x hx⟩,
    fun m => r (p hx) m.1 m.2.symm hx⟩

theorem cells : G.Cells (capTag s σ) := by
  refine ⟨h.whole,?_,?_⟩
  · rintro (_|i)
    · rw [cap_none,width_compl]
      exact ⟨h.parent.back h.inner,h.parent.small⟩
    rw [cap_some]
    exact ⟨(h.branch _).joined,(h.branch _).small⟩
  intro t k a b d
  by_cases l : t ⊆ s
  · exact h.isolate_in k l a b d
  obtain ⟨x,hx,n⟩ := Set.not_subset.mp l
  have p : tᶜ ⊆ s := by
    intro y m
    by_contra z
    exact m (k.shift hx (by simp [capTag,n,z]))
  obtain ⟨i,q⟩ := h.isolate_in k.compl p b (by simpa) (by simpa)
  rw [compl_compl] at q
  exact ⟨i,q.symm⟩

theorem adjacent (i : I) :
    G.Interval (min (G.width (zoneOf s σ i)) (G.width s)) (zoneOf s σ i) s := by
  simpa only [cap_some,cap_none,width_compl,compl_compl] using h.cells.corridor (some i) none

theorem drops (i : I) : mass (zoneOf s σ i) < mass s := by
  obtain ⟨x,a,b⟩ := Set.not_subset.mp (h.proper i)
  exact mass.grow Set.inter_subset_left a b

#print axioms cells
#print axioms adjacent
end Division

end
end SCG.Graph
