import GM.PivotLead
import GM.DirectedCut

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

namespace Pivot
variable {rot : Pivot χ.Ω3}

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}

/-- Transpositions of the three ends. -/
def Flip (p : Spin) : Prop :=
  p = Equiv.swap 0 1 ∨ p = Equiv.swap 0 2 ∨ p = Equiv.swap 1 2

def Room (rot : Pivot χ.Ω3) (T : Palette P χ) : Prop :=
  ∀ s x, T.tri.on s x → rot.active x → ∃ p : Spin, Flip p ∧ T.tri.on s (rot.act p x)

def Mobile (rot : Pivot χ.Ω3) (T : Palette P χ) : Prop :=
  ∀ s x, T.tri.on s x → rot.active x

theorem Room.pull (u : rot.Room T) (f : Base P Q) : rot.Room (T.pull f) :=
  fun s => u (f.atP s)

theorem Mobile.pull (u : rot.Mobile T) (f : Base P Q) : rot.Mobile (T.pull f) :=
  fun s => u (f.atP s)

open Critical

variable {spin : Pivot χ'.Ω3}

def Earlier (j : ℕ) (l : O) :=
  ∀ {P : SCG.Upper.Frame j} {S Shat α : Type} [TopologicalSpace S] [TopologicalSpace Shat]
    {χ : ColourScheme S α} {T : Palette P χ} {d : O},
    ∀ (m : Account T d) (cap : IsCappedSurface S Shat),
      m.level cap < l → ∀ rot : Pivot χ.Ω3, rot.Room T → rot.Mobile T → Critical T →
        ∀ A, Protected A → Ranked (T.accepted A) rot.flex (Due m cap highCharge)

structure Stage (rot : Pivot χ.Ω3) (m : Account T d) (cap : IsCappedSurface S Shat) (f : Base P Q)
    (A : Set (ColouredPainting χ)) : Prop where
  early : Earlier j (m.level cap)
  prior : Imports f (UpTo m cap)
  room : rot.Room T
  mobile : rot.Mobile T
  crit : Nonempty (Critical T)
  cls : IsPaintingClass χ A
  guard : Protected A

namespace Stage
variable {A' : Set (ColouredPainting χ')}

theorem earlier (p : Stage rot m cap f A) (n : Account T' d) (c : IsCappedSurface S' Shat')
    (v : n.level c < m.level cap) (w : spin.Room T') (u : spin.Mobile T')
    (t : Critical T') (r : Protected A') :
    Light ((T'.pull f).accepted A') spin.flex :=
  Imports.earlier p.prior v (p.early n c v spin w u t A' r)

theorem simple (p : Stage rot m cap f A) (n : Account T' d) (c : IsCappedSurface S' Shat')
    (e : IsSimplerThan Shat' Shat) (w : spin.Room T') (u : spin.Mobile T')
    (t : Critical T') (r : Protected A') :
    Light ((T'.pull f).accepted A') spin.flex :=
  p.earlier n c (Slots.genus (difficulty_lt e)) w u t r

theorem fewer (p : Stage rot m cap f A) (n : Account T' d) (c : IsCappedSurface S' Shat')
    (h : Shat' ≃ₜ Shat) (v : numCuffs S' < numCuffs S)
    (w : spin.Room T') (u : spin.Mobile T') (t : Critical T') (r : Protected A') :
    Light ((T'.pull f).accepted A') spin.flex := by
  refine p.earlier n c ?_ w u t r
  unfold Account.level
  rw [difficulty_same h]
  exact Slots.cuffs v

theorem homeo (p : Stage rot m cap f A) (n : Account T' d) (e : S' ≃ₜ S)
    (v : n.slots.value < m.slots.value ∨
      n.slots.value = m.slots.value ∧ χ'.Φ.shortSides.ncard < χ.Φ.shortSides.ncard)
    (w : spin.Room T') (u : spin.Mobile T') (t : Critical T') (r : Protected A') :
    Light ((T'.pull f).accepted A') spin.flex := by
  refine p.earlier n (cap.ofHomeo e) ?_ w u t r
  unfold Account.level
  rw [numCuffs_eq e]
  rcases v with u|⟨a,u⟩
  · exact Slots.sides u
  exact Slots.shorts a u

end Stage

#print axioms Stage.homeo

end Pivot

end Paint

end
end SCG.GMT
