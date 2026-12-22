import GM.MarkedPosition
import GM.HallSplit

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

abbrev Pack (Ω : Type) (n : ℕ) := Pair Ω (GM20.Bag Ω n)

structure Packed (n : ℕ) (R : Patchwork Ω α β) (J : Set β)
    (S : Patchwork (Pack Ω n) α β) (L : Set β) (X : β → RootedHypergraph α β) : Prop where
  part : Pieces n R S X
  high : ∀ e ∈ L, ∃ f ∈ J, (X e).edgeSet = {f} ∧ R.μ f = S.μ e ∧
    R.Δ f = S.Δ e ∧ S.φ e = Sum.inl (R.φ f)
  low : ∀ e ∈ S.G.edgeSet, e ∉ L → S.φ e = Sum.inr (bag n (R.restrict (X e)))

variable {S S' : Patchwork (Pack Ω N) α β} {X X' : β → RootedHypergraph α β}

omit [Preorder Ω] in
theorem Packed.lift (h : Packed N R J S L X) (m : FixedOff L t) :
    ∃ u, FixedOff J u ∧ ∀ e ∈ S.G.edgeSet, ∀ f ∈ (X e).edgeSet, u f = t e := by
  let E := fun f e => e ∈ S.G.edgeSet ∧ f ∈ (X e).edgeSet
  let u := fun f => if a : ∃ e, E f e then t a.choose else (1 : Spin)
  refine ⟨u,?_,?_⟩
  · intro f n
    unfold u
    split
    · rename_i a
      apply m
      intro b
      obtain ⟨g,k,r,-⟩ := h.high _ b
      have z := a.choose_spec.2
      rw [r] at z
      exact n ((mem_singleton_iff.mp z).symm ▸ k)
    rfl
  intro e he f hf
  have a : ∃ e, E f e := ⟨e,he,hf⟩
  rw [show u f = t a.choose from dite_eq_left a]
  rw [h.part.eq_of_mem a.choose_spec.1 he a.choose_spec.2 hf]

-- Adapted from GraphMinor/GM20/Section4e.lean (theorem_4_10_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem Packed.back (h : Packed N R J S L X) (k : Packed N T J' S' L' X')
    (c : matchOn (A.plus (GM20.Bag Ω N)) L S S') : matchOn A J R T := by
  obtain ⟨t,d,v,g,o⟩ := c
  obtain ⟨u,b,link⟩ := h.lift d
  refine ⟨u,b,pieces_of_local A _ u t h.part k.part o ?_⟩
  intro e he
  have hg : g e ∈ S'.G.edgeSet := o.1.edge_mem _ he
  have l := o.1.φ_le _ he
  have m : e ∈ S.dom := h.part.dom_S ▸ he
  have p := pos_of_expansion o.1 (e := e) m
  rw [Motion.φ] at l
  by_cases x : e ∈ L
  · obtain ⟨f,hf,z,a₁,a₂,a₃⟩ := h.high _ x
    rw [a₃] at l
    change DisjointUnionLE (Sum.inl (A.act (t e) (R.φ f))) _ at l
    have x' : g e ∈ L' := by
      by_contra nx
      rw [k.low _ hg nx] at l
      cases l
    obtain ⟨f',_,z',b₁,b₂,b₃⟩ := k.high _ x'
    rw [b₃] at l
    have y : A.act (t e) (R.φ f) ≤ T.φ f' := by cases l with | inl r => exact r
    refine ⟨fun _ => f',?_,?_,?_⟩
    · rw [z]
      exact injOn_singleton _ _
    · intro w _
      rw [z']
      exact mem_singleton _
    · intro w hw
      have eq := link e he w hw
      rw [z] at hw
      obtain rfl := mem_singleton_iff.mp hw
      apply EdgeMatch.of
      · rw [Motion.φ,eq]
        exact y
      change Pos v _ _ (R.Δ w) (T.Δ f')
      rw [Motion.μ,eq,a₁,b₁,a₂,b₂]
      rw [Motion.μ,a₃] at p
      exact p
  rw [d _ x,(A.plus (GM20.Bag Ω N)).one,h.low e he x] at l
  have x' : g e ∉ L' := by
    intro y
    obtain ⟨f,_,_,_,_,a₃⟩ := k.high _ y
    rw [a₃] at l
    cases l
  rw [k.low _ hg x'] at l
  have r : bag N (R.restrict (X e)) ≤ bag N (T.restrict (X' (g e))) := by
    cases l with | inr j => exact j
  obtain ⟨w,i,q,y⟩ := exists_edgeMap r
  refine ⟨w,i,q,?_⟩
  intro f hf
  have eq := (link e he f hf).trans (d _ x)
  apply EdgeMatch.of
  · rw [Motion.φ,eq,A.one]
    exact (y f hf).1
  rw [Motion.μ,eq,Motion.word_one]
  rw [Motion.μ,d _ x,Motion.word_one] at p
  exact pos_of_code h.part k.part he hf hg (q hf) p (y f hf).2

#print axioms Packed.back

end Marked

end Halls

end
end SCG.GMT
