import SCGContraction

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable [Fintype V] {σ : V → I}

namespace Contraction
variable (C : G.Contraction σ) [Fintype I]

theorem cut (u : Set I) : C.graph.width u = G.width (σ ⁻¹' u) := by
  apply Finset.card_bij (fun q _ => C.put q)
  · intro q k
    simpa only [mem_rim,Out,Set.mem_preimage,C.flip,C.start] using k
  · exact fun _ _ _ _ e => C.inj e
  intro p h
  have a := mem_rim.mp h
  have b : σ (G.mate p).1 ≠ σ p.1 := fun e =>
    a.2 (show σ (G.mate p).1 ∈ u by rw [e]; exact a.1)
  obtain ⟨q,rfl⟩ := C.expand.cover p b
  exact ⟨q,by simpa only [mem_rim,Out,Set.mem_preimage,expand,C.flip,C.start] using h,rfl⟩

omit [Fintype I] in
include C in
theorem onto : Function.Surjective σ := fun i => ⟨_,C.start (i,0)⟩

theorem cyclic (a : 5 < Fintype.card I) : C.graph.Cyclic := by
  intro u k
  rw [C.cut] at k
  have r : Solid σ (σ ⁻¹' u) := fun _ _ _ _ e h => (show _ ∈ u from e ▸ (show _ ∈ u from h))
  have d (b : Set I) (h : ∀ x ∈ σ ⁻¹' b, ∀ y ∈ σ ⁻¹' b, σ x = σ y) :
      b.Subsingleton := by
    intro i m j n
    obtain ⟨x,rfl⟩ := C.onto i
    obtain ⟨y,rfl⟩ := C.onto j
    exact h _ m _ n
  exact (C.cells.small_cut a r k).imp (d _) (d _)

#print axioms cut
#print axioms cyclic
end Contraction

end
end SCG.Graph
