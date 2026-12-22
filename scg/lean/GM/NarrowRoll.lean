import GM.ThinSharp
import GM.Narrow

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

open GM20.Thin
variable {A : Motion Ω} {U : Family P Ω} {q : Ω} {N : ℕ} {Γ Γ' : GM20.Painting S}
  {φ : Set S → Ω} {L L' : Set S → Set S} {v : S → Set S} {g : Set S → Set S}

def tilt (A : Motion Ω) (t : Set S → Spin) (Γ : GM20.Painting S) (φ : Set S → Ω) :
    GM20.Painting S :=
  { Γ with
    γ := fun e => A.word (Paint.Pivot.step t e) (φ e) (Γ.γ e)
    γ_nodup := fun e h => A.nodup _ _ (Γ.γ_nodup e h)
    γ_set := fun e h => by simp only [Motion.mem]; exact Γ.γ_set e h }

def loose (A : Motion Ω) (Γ : I → GM20.Painting S) (φ : I → Set S → Ω) (i k : I) :=
  ∃ (t : Set S → Spin) (v : S → Set S) (g : Set S → Set S),
    GM20.IsLinearInflation (tilt A t (Γ i) (φ i)) (Γ k) v g ∧
    ∀ e ∈ (Γ i).C, Paint.Bare.act A t (φ i) e ≤ φ k (g e)

omit [Preorder Ω] in
@[simp] theorem tilt_one (A : Motion Ω) (Γ : GM20.Painting S) (φ : Set S → Ω) :
    tilt A (fun _ => 1) Γ φ = Γ := by
  simp [tilt,Paint.Pivot.step]

variable [T2Space S]

omit [Preorder Ω] in
theorem transfer_roll (A : Motion Ω) (t : Set S → Spin) (φ : Set S → Ω)
    (a : IsChordData Γ L) (b : IsChordData Γ' L')
    (z : GM19.IsLinearInflation (Paint.Bare.roll A t (GM20.Thin.painting Γ L a)
      (φ ∘ back Γ L)) (GM20.Thin.painting Γ' L' b) v g) :
    GM20.IsLinearInflation (tilt A (t ∘ τ L) Γ φ) Γ' v
      (fun c => back Γ' L' (g (τ L c))) := by
  let Γ₀ := tilt A (t ∘ τ L) Γ φ
  have a₀ : IsChordData Γ₀ L := a
  have w : ∀ e ∈ (GM20.Thin.painting Γ L a).E,
      (GM20.Thin.painting Γ₀ L a₀).γ e =
      (Paint.Bare.roll A t (GM20.Thin.painting Γ L a) (φ ∘ back Γ L)).γ e := by
    intro e m
    rw [painting_E] at m
    obtain ⟨c,u,rfl⟩ := m
    change A.word (Paint.Pivot.step (t ∘ τ L) (back Γ L (τ L c)))
        (φ (back Γ L (τ L c))) (Γ.γ (back Γ L (τ L c))) =
      A.word (Paint.Pivot.step t (τ L c)) (φ (back Γ L (τ L c))) (Γ.γ (back Γ L (τ L c)))
    simp only [back_τ a u,Paint.Pivot.step,tilde_τ a u,Function.comp_apply]
  apply isLinearInflation_of_narrow a₀ b
  refine ⟨⟨z.edge_mem,z.edge_size,z.edge_injOn,z.vertex_nonempty,z.vertex_subset,
    z.vertex_connected,z.vertex_disjoint,?_⟩,z.borders_iff,z.border_edge,?_⟩
  · intro e m i
    rw [w e m]
    exact z.ends e m i
  intro e m C k r f n n'
  rw [w e m]
  exact z.orientation e m C k r f n n'

#print axioms transfer_roll

end Halls

end
end SCG.GMT
