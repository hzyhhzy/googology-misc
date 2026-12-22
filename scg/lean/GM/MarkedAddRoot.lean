import GM.MarkedUnion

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

def add (𝓕 : Set (Form α β)) (r : ℕ) : Set (Form α β) :=
  {W | ∃ B ∈ 𝓕, SameBase B.base W.base ∧ W.marks = B.marks ∧
    ∃ v f, W.base.G.roots = B.base.G.roots ++ [v] ∧ f ∈ B.base.dom ∧
      (B.base.μ f)[r]? = some v}

def Tail (r : ℕ) (Q : Patchwork Ω α β) (S : Patchwork (Pair Ω Ω) α β) (f : β) :=
  ∃ v, Q.G.roots = S.G.roots ++ [v] ∧ SameBase Q S ∧ f ∈ S.dom ∧
    (S.μ f)[r]? = some v ∧ ∀ e, S.φ e = if e = f then Sum.inr (Q.φ e) else Sum.inl (Q.φ e)

variable {S S' : Patchwork (Pair Ω Ω) α β} {f : β} {r : ℕ}

omit [Preorder Ω] in
theorem Tail.turn (A : Motion Ω) (k : Tail r R S f) (z : t f = 1) :
    Tail r (A.roll t R) ((A.plus Ω).roll t S) f := by
  obtain ⟨v,l,h,m,b,g⟩ := k
  refine ⟨v,l,aligned h ?_,m,?_,?_⟩
  · intro e _
    by_cases a : e = f
    · exact Or.inl (a ▸ z)
    rw [g,ite_eq_right a]
    exact Or.inr Iff.rfl
  · rw [Motion.μ,z,Motion.word_one,b]
  intro e
  rw [Motion.φ,Motion.φ,g]
  by_cases a : e = f
  · subst e
    rw [ite_eq_left rfl,ite_eq_left rfl,z,A.one]
    rfl
  rw [ite_eq_right a,ite_eq_right a]
  rfl

-- Adapted from GraphMinor/GM20/Section4a.lean (wellBehaved_addRootSet).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem Tail.back {Q₂ Q₂' : Patchwork Ω α β} :
    (∃ f, Tail r Q₂ S f) → (∃ f, Tail r Q₂' S' f) → Simulated S S' → Simulated Q₂ Q₂' := by
  rintro ⟨f, v, hr, hb, hf, hμ, hφ⟩ ⟨f', v', hr', hb', hf', hμ', hφ'⟩
    ⟨ηv, ηe, hη⟩
  have hfE : f ∈ S.G.edgeSet := S.dom_subset hf
  -- `η(f) = f'`, since `f'` is the only edge with a label in the copy.
  have hηf : ηe f = f' := by
    have hle := hη.1.φ_le f hfE
    rw [hφ f, hφ' (ηe f)] at hle
    by_contra hne
    simp only [ite_true, hne, ite_false] at hle
    exact nomatch hle
  -- The other labels stay in `Ω₂`.
  have hle : ∀ e ∈ S.G.edgeSet, Q₂.φ e ≤ Q₂'.φ (ηe e) := by
    intro e he
    have hl := hη.1.φ_le e he
    rw [hφ e, hφ' (ηe e)] at hl
    by_cases hef : e = f
    · subst hef
      rw [hηf] at hl ⊢
      simp only [ite_true] at hl
      cases hl with
      | inr h => exact h
    · have hne : ηe e ≠ f' := fun heq ↦ hef (hη.1.edge_injOn he hfE (heq.trans hηf.symm))
      simp only [hef, hne, ite_false] at hl
      cases hl with
      | inl h => exact h
  have hlen : S.G.roots.length = S'.G.roots.length := hη.1.roots_length
  refine ⟨ηv, ηe, realizable_transfer hη hb.symm hb'.symm (fun e he ↦ hle e (hb.edgeSet_eq ▸ he)) ?_ ?_⟩
  · simp [hr, hr', hlen]
  · intro i hi hi'
    simp only [hr, hr'] at hi hi' ⊢
    by_cases his : i < S.G.roots.length
    · have his' : i < S'.G.roots.length := hlen ▸ his
      rw [List.getElem_append_left his, List.getElem_append_left his']
      exact hη.1.roots_mem i his his'
    · have hieq : i = S.G.roots.length := by
        simp at hi
        omega
      have hi'' : ¬ i < S'.G.roots.length := hlen ▸ his
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton]
      -- `v'` is the `r`th term of `μ'(f') = μ'(η(f))`, so it lies in `η(v)`.
      obtain ⟨hr₁, hr₂⟩ := List.getElem?_eq_some_iff.mp hμ
      obtain ⟨hr₁', hr₂'⟩ := List.getElem?_eq_some_iff.mp hμ'
      have hm := hη.1.μ_mem f hf r hr₁ (by rw [hηf]; exact hr₁')
      simp only [hηf, hr₂, hr₂'] at hm
      exact hm

theorem Rated.add (h : Rated 𝓕) (r : ℕ) : Rated (Marked.add 𝓕 r) := by
  refine ⟨(wellBehaved_addRootSet h.static r).mono ?_,?_⟩
  · rintro _ ⟨W,⟨B,m,g,_,d⟩,rfl⟩
    exact ⟨_,mem_image_of_mem _ m,g,d⟩
  intro j P Ω I o w A Y U D N a G M u c
  have : WellQuasiOrderedLE (Pair Ω Ω) := wqo_disjointUnion w w
  apply h.bridge (N+1) (a.join a.paid) (fun i S L => ∃ f, Tail r (G i) S f ∧ L = M i \ {f})
  · intro s i d
    obtain ⟨W,⟨B,m,g,l,v,f,b,hf,k⟩,p,q⟩ := c s i d
    rw [l] at q
    let Q := G i
    let C := B.base.relabel (fun e => if e = f then Sum.inr (Q.φ e) else Sum.inl (Q.φ e))
    have y := g.trans p.sameBase
    refine ⟨C,_,⟨B,m,isCompletionOf_relabel _ _,q.drop f⟩,⟨?_,?_⟩,f,⟨v,?_,
      y.symm.trans (isCompletionOf_relabel _ _).sameBase,hf,k,fun _ => rfl⟩,rfl⟩
    · intro e z
      have t := (u s i d).1 e (y.edgeSet_eq ▸ z)
      by_cases w : e = f
      · unfold C
        change (Y.sum Y).on s (if e = f then _ else _)
        rw [ite_eq_left w]
        exact t
      change (Y.sum Y).on s (if e = f then Sum.inr (Q.φ e) else Sum.inl (Q.φ e))
      rw [ite_eq_right w]
      exact t
    · rintro e ⟨z,n⟩
      obtain ⟨p,h⟩ := (u s i d).2 _ z
      have t : C.φ e = Sum.inl (Q.φ e) := ite_eq_right (show e ≠ f from n)
      rw [t]
      exact ⟨p,_,h,trivial,rfl⟩
    rw [p.G_eq,b]
    rfl
  rintro i k X Z _ _ ⟨f,g,rfl⟩ ⟨f',g',rfl⟩ ⟨t,p,z⟩
  exact ⟨t,p.mono sdiff_subset,Tail.back ⟨f,g.turn A (p f (fun x => x.2 rfl))⟩ ⟨f',g'⟩ z⟩

#print axioms Rated.add

end Marked

end Halls

end
end SCG.GMT
