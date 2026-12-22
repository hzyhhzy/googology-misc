import HardyGM.Mapping
import HardyGM.Lines

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {φ : Z → S} {ψ : Y → S} {F : Set S}

variable {m : ℕ} {b : Fin m → 𝕀 → S} {inner : Fin m → Prop}
    {Φ : Frame S} {K : GM19.Drawing S} {ξ η : Fin m → ℝ → Z}

omit [T2Space Z] in
theorem cut_boundary (D : FeatureLines Φ K b inner) (h : AbstractCut b inner φ ξ η) :
    φ ⁻¹' K.U ⊆ bd Z ∧ φ '' bd Z ⊆ bd S ∪ K.U := by
  constructor
  · intro z hz
    change φ z ∈ K.U at hz
    rw [D.eqU] at hz
    obtain ⟨i, -, t, ht⟩ := mem_iUnion₂.mp hz
    have he : φ z = φ (ξ i t) := by rw [h.hξ i _ t.2, extI_coe, ht]
    rcases fib_bd h he with e | e
    · exact e ▸ h.bdξ i _ t.2
    · exact e.1
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,t,ht,he⟩ := h.cover z hz
    have hz' : φ z = extI (b i) t := he.elim
      (fun e => e.symm ▸ h.hξ i t ht) (fun e => e.symm ▸ h.hη i t ht)
    rw [hz']
    by_cases h' : inner i
    · right
      rw [D.eqU, extI_of_mem _ ht]
      exact mem_biUnion (show i ∈ {j | inner j} from h') (mem_range_self _)
    · exact .inl (D.family.onBd i h' _ ht)

omit [T2Space Z] in
theorem cut_index (D : FeatureLines Φ K b inner) (h : AbstractCut b inner φ ξ η) :
    ∃ f : Z → Option (ArcIx inner), ∀ u v, φ u = φ v → f u = f v → u = v := by
  let R : Z → Option (ArcIx inner) → Prop := fun z s =>
    match s with
    | none => z ∉ bd Z
    | some i => ∃ t ∈ Icc (0:ℝ) 1, liftArc ξ η i t = z
  have hp : ∀ z, ∃ s, R z s := by
    intro z
    by_cases hz : z ∈ bd Z
    · obtain ⟨i, hi⟩ := (boundaryArcs_of_cut D.family h).cover z hz
      exact ⟨some i, hi⟩
    · exact ⟨none,hz⟩
  choose f hf using hp
  have he : ∀ i : ArcIx inner, ∀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1),
      φ (liftArc ξ η i t) = b i.1.1 ⟨t,ht⟩ := by
    intro i t ht
    rw [← extI_of_mem (b i.1.1) ht]
    unfold liftArc
    split
    · exact h.hη _ _ ht
    · exact h.hξ _ _ ht
  refine ⟨f, ?_⟩
  intro u v a e
  have hu := hf u
  have hv := hf v
  rw [← e] at hv
  cases j : f u with
  | none =>
    rw [j] at hu
    exact (fib_bd h a).elim id (fun h' => absurd h'.1 hu)
  | some i =>
    rw [j] at hu hv
    obtain ⟨r,hr,er⟩ := hu
    obtain ⟨s,hs,es⟩ := hv
    rw [← er, ← es, he _ _ hr, he _ _ hs] at a
    have eq : r = s := congrArg Subtype.val ((D.family.arc _).2 a)
    rw [← er, ← es, eq]

end Rates.Features
end
end SCG.Hardy
