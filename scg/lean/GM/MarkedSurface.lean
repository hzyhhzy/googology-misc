import GM.MarkedPick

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

def rooms (X : GradedSurface) (F : CuffParam X.S) (Y U : Family P Ω) (q : Ω) (N : ℕ) :
    Family P (Σ R : Patchwork Ω α β, Side X F R) where
  on s i := Siding.Scheme Y U s N q i.2
  grow := by
    intro s t i g z
    refine ⟨z.all.grow g,?_,z.rare⟩
    intro c m d
    exact (z.inner _ m d).imp_right fun h => ⟨h.1,U.grow g h.2⟩

theorem on_surface (X : GradedSurface) (K : ℕ) :
    Rated (SurfaceSet (α := α) (β := β) X K) := by
  refine ⟨surface_static,?_⟩
  intro j P Ω I o w A Y U D N a G M v m
  obtain ⟨-,hfin,harc⟩ := cuff_statement.{0} X.S X.isSurface
  have hF : ∀ Θ ∈ cuffs X.S, Nonempty (Circle ≃ₜ Θ) := fun Θ hΘ => harc Θ hΘ
  let F : CuffParam X.S := fun Θ hΘ => (hF Θ hΘ).some
  obtain ⟨r,hr⟩ := (hfin.image X.ρ).bddAbove
  have hr' : ∀ Θ ∈ cuffs X.S, X.ρ Θ ≤ r := fun Θ hΘ => hr ⟨Θ,hΘ,rfl⟩
  have h : WellQuasiOrderedLE (Pair Ω (WithBot Ω)) := wqo_disjointUnion w bottom_wqo
  let E := rooms (α := α) (β := β) X F (paints Y U) (line U (WithBot Ω)) (pin Ω) (K+N+1)
  have z : Paid highCharge E ((colour A).sim Sigma.fst) :=
    Siding.paid a.core a.action (fun i => i.snd) (fun _ _ g => g) hr'
  apply z.represent (fun i b => ∃ t, b.fst = (colour A).roll t (mark (M i) (G i)))
  · intro s i d
    obtain ⟨B,k⟩ := (m s i d).choose_side F
    obtain ⟨t,C,q⟩ := pick B k (v s i d)
    exact ⟨⟨_,C⟩,q,t,rfl⟩
  rintro i l x y ⟨t,c⟩ ⟨u,d⟩ ⟨p,g⟩
  rw [c,d,Motion.roll_roll] at g
  exact unmark (Motion.both a.action.compat g)

#print axioms on_surface

end Marked

end Halls

end
end SCG.GMT
