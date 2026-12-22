import GM.DirectedStage

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}



namespace Critical

variable {Γ : GM19.Painting S} {K : GM19.Drawing S} {ψ : S' → S}
  [T2Space S] [T2Space S'] {a₀ : α} {D₀ : FrameData χ.Φ Γ K ψ} {hF : IsFeature χ.Φ K}
  {flip : Set S' → Bool} {lab : Set S' → Option α}

def slice (t : Critical T) : Critical (Slice.palette T a₀ D₀ hF flip) :=
  ⟨t.binary,t.ternary⟩

def short (t : Critical T) : Critical (Slice.shortened T a₀ D₀ hF flip lab) :=
  ⟨t.binary,t.ternary⟩

theorem orient (z : IsOrientableSurface S) (d : FrameData χ.Φ Γ K ψ) :
    IsOrientableSurface S' := by
  obtain ⟨o⟩ := z
  obtain ⟨o',_⟩ := GM19.fragmentOrientation S S' K ψ χ.isSurface χ.connected d.pull.frag o
  exact ⟨o'⟩

variable [Nonempty S']

theorem protect (r : Protected A)
    (seq : I → ColouredPainting χ) (u : ∀ i, seq i ∈ A)
    (D : ∀ i, FrameData χ.Φ (seq i).Γ K ψ) (H : ∀ i, IsAnchored (seq i).Γ K) :
    Protected (Set.range fun i => fragPainting (a₀ := a₀) D₀ hF flip (seq i) (D i) (H i)) := by
  rintro _ ⟨i,rfl⟩
  exact (r _ (u i)).fragment (D i) flip

#print axioms protect
#print axioms orient

end Critical

end Paint

end
end SCG.GMT
