import SCGCoarsen

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}
open Finset
variable {σ : V → I} {v : Set V} {i : I}

def areaOf (σ : V → I) (i : I) := {x | σ x = i}

abbrev Solid (σ : V → I) (s : Set V) := Whole Set.univ σ s

theorem Solid.shift (k : Solid σ s) (m : x ∈ s) (d : σ x = σ y) : y ∈ s :=
  k trivial trivial d m

theorem Solid.compl (h : Solid σ t) : Solid σ tᶜ :=
  fun _ _ _ _ e b c => b (h.shift c e.symm)

theorem Solid.union (h : Solid σ s) (k : Solid σ t) : Solid σ (s ∪ t) :=
  fun _ _ _ _ e b => b.imp (fun m => h.shift m e) (fun m => k.shift m e)

theorem solid_area (σ : V → I) (i : I) : Solid σ (areaOf σ i) :=
  fun _ _ _ _ e b => e.symm.trans b

def broken (σ : V → I) (t : Set V) :=
  {p : V × V | σ p.1 = σ p.2 ∧ p.1 ∈ t ∧ p.2 ∉ t}

theorem broken_left (h : Solid σ s) : broken σ (s ∪ t) ⊆ broken σ t := by
  rintro ⟨x,y⟩ ⟨d,b,c⟩
  exact ⟨d,b.resolve_left (fun a => c (Or.inl (h.shift a d))),fun a => c (Or.inr a)⟩

theorem broken_right (h : Solid σ s) : broken σ (sᶜ ∩ t) ⊆ broken σ t := by
  rintro ⟨x,y⟩ ⟨d,b,c⟩
  exact ⟨d,b.2,fun a => c ⟨h.compl.shift b.1 d,a⟩⟩

variable [Fintype V]

/-- A corridor with unsplit ends admits a cut of no greater width
that leaves all other cells intact too. -/
theorem round_all (h : ∀ i, Joined G.Adj (areaOf σ i) ∧ G.width (areaOf σ i) ≤ 3)
    (r : Solid σ s) (l : Solid σ u) (a : s ⊆ t) (b : u ⊆ tᶜ) :
    ∃ v, Solid σ v ∧ s ⊆ v ∧ u ⊆ vᶜ ∧ G.width v ≤ G.width t := by
  let p := fun v : Set V => s ⊆ v ∧ u ⊆ vᶜ ∧ G.width v ≤ G.width t
  have k : (univ.filter p).Nonempty := ⟨t,mem_filter.mpr ⟨mem_univ _,a,b,le_rfl⟩⟩
  obtain ⟨v,hv,w⟩ := exists_min_image _ (fun v => mass (broken σ v)) k
  have d := (mem_filter.mp hv).2
  refine ⟨v,?_,d⟩
  intro x y _ _ e m
  by_contra n
  have f : (x,y) ∈ broken σ v := ⟨e,m,n⟩
  have g (o : Set V) (ho : p o) (z : broken σ o ⊆ broken σ v) (a : (x,y) ∉ broken σ o) :
      False := (mass.grow z f a).not_ge (w o (mem_filter.mpr ⟨mem_univ _,ho⟩))
  have c := solid_area σ (σ x)
  rcases round_cut (h (σ x)).1 (h (σ x)).2 (t := v) ⟨x,rfl,m⟩ ⟨y,e.symm,n⟩ with z|z
  · refine g _ ⟨d.1.trans Set.subset_union_right,?_,z.trans d.2.2⟩ (broken_left c)
      (fun h => h.2.2 (Or.inl e.symm))
    intro i u' h
    exact h.elim (fun k => d.2.1 (l.shift u' k) m) (d.2.1 u')
  refine g ((areaOf σ (σ x))ᶜ ∩ v) ⟨?_,fun _ k q => d.2.1 k q.2,z.trans d.2.2⟩ (broken_right c)
    (fun h => h.2.1.1 rfl)
  intro i s'
  exact ⟨fun k => n (d.1 (r.shift s' (Eq.trans k e))),d.1 s'⟩

#print axioms round_all

end
end SCG.Graph
