import HardyGM.Pull

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S}
    {Φ : Frame S} {Γ : GM19.Painting S} {K : GM19.Drawing S} {n : ℕ}

theorem perimeter (hS : IsSurface S) (Φ : Frame S) :
    (cuffs S).ncard ≤ Φ.V.ncard ∧
    Φ.sides.ncard = Φ.V.ncard ∧ Φ.longSides.ncard ≤ Φ.V.ncard := by
  have e := Frame.ncard_sides hS Φ
  refine ⟨?_,e,(ncard_le_ncard (s := Φ.longSides) (fun _ h => h.1) Φ.finite_sides).trans e.le⟩
  choose p hp _ using Frame.two_on_cuff hS Φ
  let g : cuffs S → Φ.V := fun C => ⟨p C,(hp C).1⟩
  have hg : Injective g := by
    intro C D eq
    have h : p C = p D := congrArg Subtype.val eq
    exact Subtype.ext (cuffs_eq_of_mem C.2 D.2 (hp C).2 (h.symm ▸ (hp D).2))
  let : Finite Φ.V := Φ.finite_V
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ hg

omit [T2Space S] in
theorem handle_count (K : GM19.Drawing S) :
    Nat.card {R : Set S | R ⊆ K.V} = 2^K.V.ncard := by
  rw [Nat.card_coe_set_eq]
  exact ncard_powerset _ K.finite_V

variable {α : Type} {χ : ColourScheme S α} {a : α}
theorem frame_count (g : SheetBound ψ n) (d : FrameData χ.Φ Γ K ψ)
    (h : IsFeature χ.Φ K) (flip : Set Y → Bool) :
    let Ψ := (fragScheme χ a d h flip).Φ
    let m := (χ.Φ.V.ncard+K.V.ncard)*n
    (cuffs Y).ncard ≤ m ∧ Ψ.V.ncard ≤ m ∧ Ψ.sides.ncard ≤ m ∧ Ψ.longSides.ncard ≤ m := by
  intro Ψ m
  have v : Ψ.V.ncard ≤ m := frame_marks (Φ := χ.Φ) (K := K) g
  obtain ⟨hc,hs,hl⟩ := perimeter d.pull.frag.isSurface Ψ
  exact ⟨hc.trans v,v,hs.le.trans v,hl.trans v⟩

theorem painting_count [Nonempty Y] (g : SheetBound ψ n) (d : FrameData χ.Φ Γ K ψ)
    (h : IsFeature χ.Φ K) (flip : Set Y → Bool) (x : ColouredPainting χ)
    (u : FrameData χ.Φ x.Γ K ψ) (r : IsAnchored x.Γ K) :
    let z := fragPainting (a₀ := a) d h flip x u r
    z.Γ.E.ncard ≤ (x.Γ.E.ncard + K.V.ncard)*n + x.Γ.E.ncard ∧
    z.Γ.V.ncard ≤ (x.Γ.V.ncard + K.V.ncard)*n ∧
    (∀ e, z.φ e = a ∨ ∃ f ∈ x.Γ.E, z.φ e = x.φ f) := by
  intro z
  refine ⟨pulled_edges g u, g.union x.Γ.finite_V K.finite_V, ?_⟩
  intro e
  change fragφ x ψ a e = a ∨ ∃ f ∈ x.Γ.E, fragφ x ψ a e = x.φ f
  by_cases h : ψ '' e ∈ x.Γ.E
  · exact .inr ⟨_,h,fragφ_eq h⟩
  · exact .inl (by simp [fragφ,h])

#print axioms frame_count
#print axioms painting_count

end Rates.Features
end
end SCG.Hardy
