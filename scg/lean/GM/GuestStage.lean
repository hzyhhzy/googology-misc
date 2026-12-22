import GM.GuestAccess
import GM.GateBack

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


namespace Pivot.Guests
open Pins
variable {rot : Pivot χ.Ω3} {N : ℕ} {q : α ⊕ α} {v : List (α ⊕ α)}

def Case (N n g k : ℕ) : Prop :=
  ∀ {j} {P : SCG.Upper.Frame j} {S Shat α : Type} [TopologicalSpace S]
    [TopologicalSpace Shat] {χ : ColourScheme S α} {T : Palette P χ}
    {v : List (α ⊕ α)} {A : Set (ColouredPainting χ)},
    IsCappedSurface S Shat → v.length = n → difficulty Shat = g → numCuffs S = k →
    ∀ rot : Pivot χ.Ω3, Access rot T v → Protected A → Scarce A N v →
    Paid highCharge (T.accepted A) rot.flex

def Earlier (N n : ℕ) := ∀ g k, Case N n g k

structure Stage (rot : Pivot χ.Ω3) (cap : IsCappedSurface S Shat) (T : Palette P χ) (A : Set (ColouredPainting χ))
    (v : List (α ⊕ α)) (N : ℕ) : Prop where
  simple : ∀ g, g < difficulty Shat → ∀ k, Case N v.length g k
  fewer : ∀ k, k < numCuffs S → Case N v.length (difficulty Shat) k
  equip : Access rot T v
  cls : IsPaintingClass χ A
  guard : Protected A
  count : Scarce A N v

variable {movement : Pivot χ'.Ω3} {u : List (β ⊕ β)}

theorem Stage.genus (p : Stage rot cap T A v N) (W : Palette P χ') (c : IsCappedSurface S' Shat')
    (h : IsSimplerThan Shat' Shat) {B : Set (ColouredPainting χ')}
     (w : Access movement W u)
    (a : Protected B) (r : Scarce B N u) (l : u.length = v.length) :
    Paid highCharge (W.accepted B) movement.flex :=
  p.simple _ (difficulty_lt h) _ c l rfl rfl movement w a r

theorem Stage.cuffs (p : Stage rot cap T A v N) (W : Palette P χ') (c : IsCappedSurface S' Shat')
    (e : Shat' ≃ₜ Shat) (k : numCuffs S' < numCuffs S)
    {B : Set (ColouredPainting χ')}
    (w : Access movement W u)
    (a : Protected B) (r : Scarce B N u) (l : u.length = v.length) :
    Paid highCharge (W.accepted B) movement.flex :=
  p.fewer _ k c l (difficulty_same e) rfl movement w a r

#print axioms Stage.cuffs

end Pivot.Guests

end Paint

end
end SCG.GMT
