import GM.NarrowSharp
import GM.Hulled
import GM.OrbitPrice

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

namespace Siding

variable {A : Motion Ω} {U : Family P Ω} {q : Ω} {N : ℕ} {B : Side X F H}
  {c : Set X.S} {t : Set X.S → Spin} {w : β → Spin}

abbrev Axis (A : Motion Ω) (K : ℕ) : Motion (LabelOrder Ω K) :=
  A.plus (Ω × GM20.Discrete (CellCode K))

def Positioned (B : Side X F H) (t : Set X.S → Spin) (w : β → Spin) :=
  ∀ c ∈ B.Γ.C, w (B.h.cell c) = Paint.Pivot.step t c

omit [Preorder Ω] in
theorem exists_position (B : Side X F H) (t : Set X.S → Spin) : ∃ w, Positioned B t w :=
  ⟨Paint.Pivot.step t ∘ Function.invFunOn B.h.cell B.Γ.C,
    fun _ m => congrArg (Paint.Pivot.step t) (B.h.cell_bijOn.injOn.leftInvOn_invFunOn m)⟩

abbrev altered (A : Motion Ω) (K : ℕ) (B : Side X F H) (t : Set X.S → Spin) :=
  tilt (Axis A K) t B.Γ (B.ψ K)

theorem two (A : Motion Ω) (K : ℕ) (B : Side X F H) (t : Set X.S → Spin)
    (m : c ∈ B.Γ.C) (u : GM20.Painting.IsBorder c) :
    (altered A K B t).γ c = B.Γ.γ c := by
  change (Axis A K).word (Paint.Pivot.step t c) (B.ψ K c) (B.Γ.γ c) = _
  rw [Paint.Pivot.skip _ (B.Γ.border_cell c m u).1, Motion.word_one]

def hull (A : Motion Ω) (K : ℕ) (B : Side X F H) (t : Set X.S → Spin) :
    GM20.Hull (X := X) (altered A K B t) H.G.toHypergraph :=
  ⟨B.h.node,B.h.cell,B.h.border,B.h.node_injOn,B.h.node_mem,B.h.cell_bijOn,
    B.h.inc_iff,B.h.border_subset,B.h.border_disjoint,B.h.border_ncard,B.h.border_cuffs,
    B.h.vertexSet_eq,B.h.ends_internal,B.h.ends_border,B.h.border_order⟩

def cycle (A : Motion Ω) (K : ℕ) (B : Side X F H) (t : Set X.S → Spin)
    (Θ : Set X.S) (u : Θ ∈ cuffs X.S) : CuffCycle (altered A K B t) (F Θ u) :=
  let C := B.C Θ u
  ⟨C.k,C.two_le,C.T,C.strictMono,C.T_add,C.cell,C.cell_add,C.pos_mem,C.exists_pos,
    C.cell_mem,C.cell_inter,C.tilde_eq,C.cell_ne,C.exists_cell⟩

def side (A : Motion Ω) (K : ℕ) (p : Positioned B t w) : Side X F (A.roll w H) where
  Γ := altered A K B t
  h := hull A K B t
  M := B.M
  π := B.π
  C := cycle A K B t
  three_connected := B.three_connected
  free_internal := B.free_internal
  M_mem := by
    intro c m u a b g
    rw [two _ _ _ _ m u] at g
    exact B.M_mem c m u a b g
  roots_nil := B.roots_nil
  dom_eq := B.dom_eq
  μ_internal := by
    intro c m u
    change (A.roll w H).μ (B.h.cell c) =
      ((Axis A K).word (Paint.Pivot.step t c) (B.ψ K c) (B.Γ.γ c)).map B.h.node
    rw [Motion.μ,p _ m,B.μ_internal _ m u,Paint.Pivot.map_word,B.ψ_internal _ u]
    rfl
  labelled := by
    intro Θ u
    let l := B.labelled Θ u
    refine ⟨l.nodup,l.set_eq,l.length_eq,?_,l.link⟩
    intro i
    let z := l.pair i
    exact ⟨z.isPairing,z.verts_eq,z.adj,z.components⟩

#print axioms side

end Siding

end Halls

end
end SCG.GMT
