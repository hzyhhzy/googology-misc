import GM.PinMap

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


namespace Pins
variable {N : ℕ} {q : α ⊕ α} {v : List (α ⊕ α)} {e : Set S}
  {z : ColouredPainting χ'} {q' : β ⊕ β} {u : List (β ⊕ β)}

def trim (T : Palette P χ) (q : α ⊕ α) : Palette P χ := ⟨T.cut q,T.rim⟩

theorem Budget.tail (g : Budget T (q::v)) : Budget (trim T q) v := by
  let c := g.clean.some
  have b : ∀ s z, (erase (trim T q) v).main.on s z → (erase T (q::v)).main.on s z := by
    rintro s z ⟨⟨w,k⟩,n⟩
    refine ⟨w,?_⟩
    intro y e
    rcases List.mem_cons.mp e with rfl|e
    · exact k
    exact n y e
  refine ⟨⟨g.funded.main.sub (fun _ _ m => m.1),g.funded.rim⟩,
    fun _ e => g.legal _ (List.mem_cons_of_mem _ e),⟨?_,c.ternary.weak (fun s x => b s (.inr x))⟩⟩
  exact fun _ _ _ _ h k => c.binary _ _ _ _ (b _ _ h) (b _ _ k)

variable {Γ : GM19.Painting S} {K : GM19.Drawing S} {ψ : S' → S}
  [T2Space S] [T2Space S'] {a₀ : α} {D₀ : FrameData χ.Φ Γ K ψ}
  {hF : IsFeature χ.Φ K} {flip : Set S' → Bool}

theorem Budget.cut (g : Budget T v) : Budget (Slice.palette T a₀ D₀ hF flip) v := by
  refine ⟨⟨g.funded.main,?_⟩,?_,?_⟩
  · intro t
    rw [Slice.same t]; exact g.funded.rim (Slice.old t)
  · intro q h
    have z := g.legal _ h
    cases q <;> exact z
  let c := g.clean.some
  exact ⟨⟨c.binary,c.ternary⟩⟩

#print axioms Budget.tail
#print axioms Budget.cut

end Pins

end Paint

end
end SCG.GMT
