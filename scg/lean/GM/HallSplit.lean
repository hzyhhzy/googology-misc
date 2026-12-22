import GM.HallVertex
import GraphMinor.GM20.Section4e
import GraphMinor.GM20.Section4f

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

open GraphMinor.GM10 Hypergraph
variable {𝓕 𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)}

theorem subseq {l m : List Ω} (h : Subword (· ≤ ·) l m) :
    List.SublistForall₂ (· ≤ ·) l m := by
  induction h with
  | nil l =>
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons_right ih
  | skip _ h => exact .cons_right h
  | cons a _ h => exact .cons a h

def bagSupply (Y : Family P Ω) (k : ℕ) : Family P (GM20.Bag Ω k) :=
  Family.pi (fun _ : EdgeCode k => Y.words)

theorem bags (h : Paid b0 Y (· ≤ ·)) (k : ℕ) :
    Paid b0 (bagSupply Y k) (· ≤ ·) := by
  have p : Paid b0 (Family.pi (fun _ : EdgeCode k => Y.words))
      (each (fun _ => Subword (· ≤ ·))) := Paid.pi h.vis (fun _ => h.words)
  exact p.rename (f := fun x => x) (fun _ _ g => g)
    (fun _ _ _ _ _ u c => subseq (u c))

omit [Preorder Ω] in
theorem bag_on (k : ℕ) (u : uses Y s H) : (bagSupply Y k).on s (GM20.bag k H) := by
  intro c a v
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp v
  exact u e (mem_edgesOfCode.mp h).1

namespace Steady

-- Adapted from GraphMinor/GM20/Section4e.lean (theorem_4_10_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem split {𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁)
    (hrem : ∀ P ∈ 𝓕₁, P.IsRemovable) (h₂ : ∀ P₂ ∈ 𝓕₂, ∃ P₁ ∈ 𝓕₁, IsCondensation P₁ P₂) :
    Steady b0 𝓕₂ := by
  obtain ⟨N, hN⟩ := theorem_4_1_proof h.static
  refine by_code h (theorem_4_10_proof h.static hrem h₂) fun Ω₂ _ hΩ₂ ↦ ⟨Bag Ω₂ N, inferInstance, wqo_bag hΩ₂ N,
    fun Q S ↦ ∃ A, Pieces N Q S A ∧ ∀ e ∈ S.G.edgeSet, S.φ e = bag N (Q.restrict (A e)), ?_, ?_, ?_⟩
  · rintro Q ⟨P₂, hP₂, hQ⟩
    obtain ⟨P₁, hP₁, hV, hr, hd₁, hd₂, A, hA, hU, hdis, hfeas⟩ := h₂ P₂ hP₂
    have hb := hQ.sameBase
    refine ⟨P₁.relabel fun e ↦ bag N (Q.restrict (A e)), ⟨P₁, hP₁, isCompletionOf_relabel _ _⟩, A,
      ?_, fun _ _ ↦ rfl⟩
    exact
    { vertexSet_eq := hV.trans hb.vertexSet_eq.symm
      roots_eq := hr.trans (congrArg (·.roots) hQ.G_eq).symm
      dom_S := hd₁
      dom_Q := hb.dom_eq.trans (hd₂.trans hb.edgeSet_eq.symm)
      le := fun e he ↦ hb.hyper ▸ (hA e he).1
      vertexSet_A := fun e he ↦ (hA e he).2.1
      roots_A := fun e he ↦ (hA e he).2.2
      iUnion_eq := hU.trans hb.edgeSet_eq.symm
      disjoint := hdis
      feasible := fun e he K hK ↦ feasible_transfer hb (hA e he).1 (hfeas e he K hK)
      removable := fun e he ↦ hrem P₁ hP₁ e he
      roots_le := fun e he ↦ by
        rw [(hA e he).2.2]
        exact hN P₁ hP₁ e (hd₁ ▸ he) }
  · rintro Q - Q' - S S' ⟨A, hP, hφ⟩ ⟨A', hP', hφ'⟩ ⟨ηv, ηe, hη⟩
    refine simulated_of_pieces hP hP' hη fun e he ↦ ?_
    have hle := hη.1.φ_le e he
    rw [hφ e he, hφ' _ (hη.1.edge_mem e he)] at hle
    obtain ⟨g, hi, hm, hg⟩ := exists_edgeMap hle
    exact ⟨g, hi, hm, hg⟩
  intro j P Y y
  refine ⟨_,bags y _,?_⟩
  rintro s Q S ⟨A,h,g⟩ u e a
  rw [g e a]
  exact bag_on _ (u.restrict (h.le _ a))

-- Adapted from GraphMinor/GM20/Section4f.lean (theorem_4_11_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem star {𝓕₁ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁)
    (ha : ∀ P ∈ 𝓕₁, IsActive P) :
    Steady b0 {P₂ | ∃ P₁ ∈ 𝓕₁, IsComplemented P₁.G P₂.G ∧ P₂.G.roots = P₁.G.roots ∧
      IsCompletionOf (P₁.restrict P₂.G) P₂} := by
  refine by_code h (theorem_4_11_proof h.static ha) fun Ω₂ _ hΩ₂ ↦ ⟨StarLabel Ω₂, inferInstance, wqo_starLabel hΩ₂,
    fun Q S ↦ StarStep Q S ∧ ∀ e, S.φ e = starLabel Q e, ?_, ?_, ?_⟩
  · rintro Q ⟨P₂, ⟨P₁, hP₁, hc, hr, hres⟩, hQ⟩
    have hG : Q.G = P₂.G := hQ.G_eq
    have hrel : IsCompletionOf (P₁.restrict P₂.G)
        ((P₁.relabel (starLabel Q)).restrict P₂.G) :=
      ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    refine ⟨P₁.relabel (starLabel Q), ⟨P₁, hP₁, isCompletionOf_relabel _ _⟩,
      ⟨?_, ?_, ?_, ha P₁ hP₁⟩, fun _ ↦ rfl⟩
    · rw [hG]
      exact hc
    · rw [hG]
      exact hr
    · rw [hG]
      exact hrel.symm.trans (hres.trans hQ)
  · rintro Q - Q' - S S' ⟨hS, hφ⟩ ⟨hS', hφ'⟩ ⟨ηv, ηe, hη⟩
    have hl : ∀ e ∈ S.G.edgeSet, _ := fun e he ↦ by
      have := hη.1.φ_le e he
      rw [hφ, hφ'] at this
      exact starLabel_le this
    exact simulated_of_starStep hS hS' hη (fun e he ↦ (hl e he).1)
      fun e he ↦ (hl e (hS.compl.le.edgeSet_subset he)).2 he
  intro j P Y y
  have : Finite (GM20.Discrete Unit) := (inferInstance : Finite Unit)
  have t : Paid b0 (allOf P (GM20.Discrete Unit)) (· ≤ ·) :=
    Paid.finite y.vis _ _ (fun _ => le_rfl)
  refine ⟨_,paid_choice y t,?_⟩
  rintro s Q S ⟨_,g⟩ u e a
  rw [g]
  unfold starLabel
  by_cases m : e ∈ Q.G.edgeSet
  · erw [ite_eq_left m]
    exact u e m
  erw [ite_eq_right m]
  trivial

#print axioms split
#print axioms star
end Steady

end Halls

end
end SCG.GMT
