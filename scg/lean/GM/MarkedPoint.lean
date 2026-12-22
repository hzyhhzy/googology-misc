import GM.MarkedNewPoint

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

-- Adapted from GraphMinor/GM20/Section4c.lean (theorem_4_7_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem point_back {Q Q' : Patchwork Ω α β} {S S' : Patchwork (StepLabel Ω N) α β}
    {f f' : β} {v v' : α}
    (x : NewPoint Q N S v {f}) (y : NewPoint Q' N S' v' {f'})
    (hr : Q.G.roots = S.G.roots) (hr' : Q'.G.roots = S'.G.roots)
    (w : Simulated S S') : Simulated Q Q' := by
  obtain ⟨hS,hφ⟩ := x
  obtain ⟨hS',hφ'⟩ := y
  obtain ⟨ηv,ηe,hη⟩ := w
  have hl : ∀ e ∈ S.G.edgeSet, _ := fun e he ↦ by
    have := hη.1.φ_le e he
    rw [hφ, hφ'] at this
    exact stepLabel_le this
  have hf : f ∈ S.G.edgeSet := S.dom_subset (hS.A_subset rfl)
  have hηf : ηe f = f' := (hl f hf).1.mp rfl
  refine simulated_of_vertexStep hS hS' hη (fun e he ↦ (hl e he).1) ?_ (fun e he ↦ (hl e he).2.1)
    ?_ ?_ ?_
  · rintro e rfl
    exact (hl e hf).2.2 rfl
  · rw [hr, hr']
    exact hη.1.roots_length
  · intro i hi hi'
    simp only [hr, hr'] at hi hi' ⊢
    rw [addVertex_of_ne fun h ↦ hS.v_notMem (by
      rw [← h]
      exact S.G.roots_subset _ (List.getElem_mem hi))]
    exact hη.1.roots_mem i hi hi'
  · rintro e ⟨he, hne⟩ δ hδ
    have hef : e ∉ ({f'} : Set β) := fun h ↦ hne ⟨f, hf, hηf.trans h.symm⟩
    rw [hS'.ends_ne e he hef, hS'.Δ_ne e he hef]
    have : ({v'} : Set α) ∩ S'.G.ends e = ∅ := by
      rw [Set.singleton_inter_eq_empty]
      exact fun h ↦ hS'.v_notMem (S'.G.vertex_mem_of_inc h)
    rw [this, sup_emptySubgraph_empty]
    exact hδ

def extend (𝓕 : Set (Form α β)) := {W : Form α β |
  ∃ B ∈ 𝓕, B.marks = W.marks ∧ ∃ f v, IsOneVertexExtension B.base W.base f v}

theorem Rated.extend (h : Rated 𝓕) : Rated (Marked.extend 𝓕) := by
  refine ⟨theorem_4_7_proof h.static ?_,?_⟩
  · rintro _ ⟨W,⟨B,m,_,v⟩,rfl⟩
    exact ⟨B.base,mem_image_of_mem _ m,v⟩
  obtain ⟨N,hN⟩ := theorem_4_1_proof h.static
  intro j P Ω I _ w A Y U D K a G M u c
  have : WellQuasiOrderedLE (StepLabel Ω (N+1)) := wqo_stepLabel w _
  apply h.bridge (K+1) (a.join (ticket_price a.paid (N+1)))
    (fun i S L => ∃ f v, L = M i \ {f} ∧ NewPoint (G i) (N+1) S v {f} ∧ (G i).G.roots = S.G.roots)
  · intro s i d
    obtain ⟨W,⟨B,m,g,f,v,hx⟩,hQ,r⟩ := c s i d
    rw [← g] at r
    let Q := G i
    let P₂ := W.base
    let P₁ := B.base
    let S := P₁.relabel (stepLabel Q P₁ v {f} (N+1))
    have hP₁ : P₁ ∈ covers 𝓕 := mem_image_of_mem _ m
    change IsOneVertexExtension P₁ P₂ f v at hx
    change IsCompletionOf P₂ Q at hQ
    have hb : SameBase P₂ Q := hQ.sameBase
    have hends : ∀ e, Q.G.ends e = P₂.G.ends e := fun e ↦ by simp only [Hypergraph.ends, hb.inc_eq]
    have step : NewPoint Q (N+1) S v {f} := by
      refine ⟨?_,fun _ => rfl⟩
      refine
        { v_notMem := hx.v_notMem
          vertexSet_eq := hb.vertexSet_eq.trans hx.vertexSet_eq
          edgeSet_eq := hb.edgeSet_eq.trans hx.edgeSet_eq
          dom_eq := hb.dom_eq.trans hx.dom_eq
          A_subset := singleton_subset_iff.mpr hx.f_mem
          ends_ne := fun e he hef ↦ (hends e).trans (hx.ends_ne e he hef)
          μ_ne := fun e he hef ↦ (hb.μ_eq (hx.dom_eq ▸ he)).trans (hx.μ_ne e he hef)
          Δ_ne := fun e he hef ↦ (hb.Δ_eq (hx.edgeSet_eq ▸ he)).trans (hx.Δ_ne e he hef)
          μ_subset := ?_
          length_le := ?_ }
      · rintro e rfl x hxm
        have hfd : e ∈ Q.dom := by rw [hb.dom_eq, hx.dom_eq]; exact hx.f_mem
        have h₁ : x ∈ {x | x ∈ Q.μ e} := hxm
        rw [Q.μ_set e hfd, hends, hx.ends_f, ← P₁.μ_set e hx.f_mem] at h₁
        rcases h₁ with h₁ | rfl
        · exact List.mem_append_left _ h₁
        · simp
      · rintro e rfl
        have := hN P₁ hP₁ e hx.f_mem
        simp only [List.length_append, List.length_singleton]
        exact Nat.succ_le_succ this
    refine ⟨S,_,⟨B,m,isCompletionOf_relabel _ _,r.drop f⟩,
      step.valid A ⟨(u _ _ d).1,fun _ j => (u _ _ d).2 _ j.1⟩ (Set.disjoint_left.mpr fun _ x y => x.2 y),
      f,v,rfl,step,?_⟩
    change Q.G.roots = _
    rw [hQ.G_eq,hx.roots_eq]
    rfl
  rintro i k S T _ _ ⟨f,v,rfl,b,o⟩ ⟨f',v',rfl,b',o'⟩ ⟨t,m,z⟩
  exact ⟨t,m.mono sdiff_subset,point_back (b.turn A (fun e he => m _ (fun y => y.2 he))) b' o o' z⟩

#print axioms Rated.extend

end Marked

end Halls

end
end SCG.GMT
