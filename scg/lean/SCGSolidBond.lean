import SCGMakeWhole

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}
open Finset
variable {σ : V → I} {v : Set V}

theorem Solid.cluster_of (h : Solid σ t) (j : ∀ i, Joined G.Adj (areaOf σ i)) (x : V) :
    Solid σ (cluster G.Adj t x) := by
  intro y z _ _ e a
  have u := cluster_sub _ _ _ a
  rw [← cluster_same a]
  exact ⟨areaOf σ (σ y),fun _ b => h.shift u (Eq.symm b),j _,rfl,e.symm⟩

variable [Fintype V]

theorem min_joined (a : Joined G.Adj Set.univ) (j : ∀ i, Joined G.Adj (areaOf σ i))
    (b : Joined G.Adj s) (d : s ⊆ t) (m : Solid σ t)
    (h : ∀ v, s ⊆ v → v ⊆ t → Solid σ v → G.width t ≤ G.width v) : Joined G.Adj t := by
  obtain ⟨x,r⟩ := b.some
  let c := cluster G.Adj t x
  have p : s ⊆ c := fun _ k => ⟨s,d,b,r,k⟩
  have q : c ⊆ t := cluster_sub ..
  have l := h c p q (m.cluster_of j x)
  by_cases e : t ⊆ c
  · rw [Set.Subset.antisymm e q]
    exact joined_cluster (d r)
  obtain ⟨y,f,g⟩ := Set.not_subset.mp e
  have u : ¬Touches G.Adj c (t \ c) := by
    rintro ⟨z,k,w,⟨m,n⟩,rfl|e⟩
    · exact n k
    exact n (cluster_add (fun _ _ => Adj.symm) k e m)
  have i : Disjoint c (t \ c) := Set.disjoint_left.mpr fun _ v w => w.2 v
  have z := width_separate i u
  have eq : c ∪ (t \ c) = t := by
    ext x
    exact ⟨fun k => k.elim (fun f => q f) And.left,fun k =>
      (em (x ∈ c)).imp_right (And.intro k)⟩
  rw [eq] at z
  have w := positive_width (s := t \ c) a ⟨y,f,g⟩ ⟨x,fun k => k.2 (p r)⟩
  omega

theorem solid_bond (a : Joined G.Adj Set.univ)
    (j : ∀ i, Joined G.Adj (areaOf σ i) ∧ G.width (areaOf σ i) ≤ 3)
    (r : Solid σ s) (l : Solid σ u) (x : Joined G.Adj s) (y : Joined G.Adj u)
    (d : s ⊆ t) (k : u ⊆ tᶜ) :
    ∃ v, s ⊆ v ∧ u ⊆ vᶜ ∧ G.width v ≤ G.width t ∧ Solid σ v ∧
      Joined G.Adj v ∧ Joined G.Adj vᶜ := by
  let p := fun v => Solid σ v ∧ s ⊆ v ∧ u ⊆ vᶜ
  obtain ⟨w,f,b,c,h⟩ := round_all j r l d k
  have m : (univ.filter p).Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,f,b,c⟩⟩
  obtain ⟨v,z,g⟩ := exists_min_image _ G.width m
  obtain ⟨q,v₁,v₂⟩ := (mem_filter.mp z).2
  have step (o) (r : Solid σ o) (u' : s ⊆ o) (v' : u ⊆ oᶜ) : G.width v ≤ G.width o :=
    g _ (mem_filter.mpr ⟨mem_univ _,r,u',v'⟩)
  refine ⟨v,v₁,v₂,(step _ f b c).trans h,q,?_,?_⟩
  · exact min_joined a (fun i => (j i).1) x v₁ q
      (fun _ n e h => step _ h n (fun _ q w => v₂ q (e w)))
  refine min_joined a (fun i => (j i).1) y v₂ q.compl ?_
  intro o n e h
  rw [width_compl,← width_compl G o]
  exact step _ h.compl (fun _ d m => e m (v₁ d)) (by rwa [compl_compl])

#print axioms solid_bond

end
end SCG.Graph
