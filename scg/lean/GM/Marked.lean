import GM.SideMeter
import GM.Bottom
import GM.HallRoots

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

/-- The ordinary supply pays for all recorded labels. Only the part
used at a marked edge needs a separate, sharper account. -/
structure Offer (A : Motion Ω) (Y U : Family P Ω) : Prop where
  compat : A.Compatible (· ≤ ·)
  paid : Paid highCharge Y (· ≤ ·)
  meter : Nonempty (Meter U (· ≤ ·) Ω₃)
  live : ∀ s x, U.on s x → A.active x
  swap : ∀ s x, U.on s x → ∃ p, Paint.Pivot.Flip p ∧ U.on s (A.act p x)

def Valid (A : Motion Ω) (Y U : Family P Ω) (s : P.Pt)
    (R : Patchwork Ω α β) (J : Set β) :=
  uses Y s R ∧ ∀ e ∈ J, ∃ p, U.on s (A.act p (R.φ e))

def FixedOff (J : Set β) (t : β → Spin) := ∀ e ∉ J, t e = 1

def matchOn (A : Motion Ω) (J : Set β) (R T : Patchwork Ω α β) :=
  ∃ t, FixedOff J t ∧ Simulated (A.roll t R) T

def matching (A : Motion Ω) (G : I → Patchwork Ω α β) (M : I → Set β) (i k : I) :=
  matchOn A (M i) (G i) (G k)

structure Form (α β : Type) where
  base : UnlabeledPatchwork α β
  marks : Set β
  subset : marks ⊆ base.G.edgeSet

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}


/-- At most N of the distinguished edges are exempted. -/
structure Leaves (L J : Set β) (N : ℕ) : Prop where
  sub : J ⊆ L
  few : (L \ J).ncard ≤ N

def Fits (𝓕 : Set (Form α β)) (N : ℕ) (R : Patchwork Ω α β) (J : Set β) :=
  ∃ W ∈ 𝓕, IsCompletionOf W.base R ∧ Leaves W.marks J N

def covers (𝓕 : Set (Form α β)) : Set (UnlabeledPatchwork α β) :=
  Form.base '' 𝓕

structure Rated (𝓕 : Set (Form α β)) : Prop where
  static : GM20.WellBehaved (covers 𝓕)
  pay : ∀ {j} {P : Frame j} {Ω I : Type} [Preorder Ω] [WellQuasiOrderedLE Ω]
    {A : Motion Ω} {Y U : Family P Ω} {D : Family P I} {N : ℕ},
    Offer A Y U → ∀ (G : I → Patchwork Ω α β) (M : I → Set β),
    (∀ s i, D.on s i → Valid A Y U s (G i) (M i)) →
    (∀ s i, D.on s i → Fits 𝓕 N (G i) (M i)) →
      Paid highCharge D (matching A G M)

theorem Valid.live (a : Offer A Y U) (u : Valid A Y U s R J) (m : e ∈ J) :
    A.active (R.φ e) := by
  obtain ⟨p,z⟩ := u.2 e m
  exact (A.stays _ _).mp (a.live _ _ z)

omit [Preorder Ω] in
theorem Fits.sub (a : Fits 𝓕 N R J) : J ⊆ R.G.edgeSet := by
  obtain ⟨W,_,b,c⟩ := a
  rw [b.G_eq]
  exact c.sub.trans W.subset

omit [Preorder Ω] in
theorem Fits.under (a : Fits 𝓕 N R J) : R ∈ GM20.completions Ω (covers 𝓕) := by
  obtain ⟨W,m,b,_⟩ := a
  exact ⟨_,mem_image_of_mem _ m,b⟩

theorem Rated.mono (h : Rated 𝓕) (e : 𝓗 ⊆ 𝓕) : Rated 𝓗 := by
  refine ⟨h.static.mono (image_mono e),?_⟩
  intro _ _ _ _ _ _ _ _ _ _ N a G M u c
  refine h.pay (N := N) a G M u ?_
  intro s i d
  obtain ⟨W,m,b,z⟩ := c s i d
  exact ⟨W,e m,b,z⟩

#print axioms Rated.mono

end Marked

end Halls

end
end SCG.GMT
