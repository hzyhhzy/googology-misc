import GM.PinWheel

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

/-- Fewer markers allow any new surface and any paid boundary. At the
same number of markers only geometric simplification can recurse. -/
def Case (N n g k : ℕ) : Prop :=
  ∀ {j} {P : SCG.Upper.Frame j} {S Shat α : Type} [TopologicalSpace S]
    [TopologicalSpace Shat] {χ : ColourScheme S α} {T : Palette P χ}
    {v : List (α ⊕ α)} {A : Set (ColouredPainting χ)},
    IsCappedSurface S Shat → v.length = n → difficulty Shat = g → numCuffs S = k →
    IsOrientableSurface S → Budget T v → Together A → Protected A → Scarce A N v →
    Paid highCharge (T.accepted A) linear

def Earlier (N n : ℕ) := ∀ g k, Case N n g k

structure Stage (cap : IsCappedSurface S Shat) (T : Palette P χ) (A : Set (ColouredPainting χ))
    (v : List (α ⊕ α)) (N : ℕ) : Prop where
  simple : ∀ g, g < difficulty Shat → ∀ k, Case N v.length g k
  fewer : ∀ k, k < numCuffs S → Case N v.length (difficulty Shat) k
  ori : IsOrientableSurface S
  equip : Budget T v
  cls : IsPaintingClass χ A
  guard : Protected A
  count : Scarce A N v

theorem Stage.genus (p : Stage cap T A v N) (W : Palette P χ') (c : IsCappedSurface S' Shat')
    (h : IsSimplerThan Shat' Shat) {B : Set (ColouredPainting χ')}
    (g : Together B) (o : IsOrientableSurface S') (w : Budget W u)
    (a : Protected B) (r : Scarce B N u) (l : u.length = v.length) :
    Paid highCharge (W.accepted B) linear :=
  p.simple _ (difficulty_lt h) _ c l rfl rfl o w g a r

theorem Stage.cuffs (p : Stage cap T A v N) (W : Palette P χ') (c : IsCappedSurface S' Shat')
    (e : Shat' ≃ₜ Shat) (k : numCuffs S' < numCuffs S)
    {B : Set (ColouredPainting χ')} (g : Together B)
    (o : IsOrientableSurface S') (w : Budget W u)
    (a : Protected B) (r : Scarce B N u) (l : u.length = v.length) :
    Paid highCharge (W.accepted B) linear :=
  p.fewer _ k c l (difficulty_same e) rfl o w g a r

#print axioms Stage.cuffs

end Pins

end Paint

end
end SCG.GMT
