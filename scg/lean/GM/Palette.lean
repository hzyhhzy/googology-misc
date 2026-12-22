import GM.PaintTangles
import GM.Difficulty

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

abbrev insideRel (χ : ColourScheme S α) := either χ.Ω2.le χ.Ω3.le

/-- The two arities are kept separate, so that intermediate colour schemes
need no disjointness assumptions. A long side has its own supply. -/
structure Palette (P : SCG.Upper.Frame j) (χ : ColourScheme S α) where
  main : Family P (α ⊕ α)
  rim : χ.Φ.longSides → Family P α

namespace Palette

variable (T : Palette P χ)

def Allows (s : P.Pt) (x : ColouredPainting χ) : Prop :=
  (∀ e ∈ x.Γ.E, Painting.IsInternal e → (tilde e).ncard = 2 → T.main.on s (.inl (x.φ e))) ∧
  (∀ e ∈ x.Γ.E, Painting.IsInternal e → (tilde e).ncard = 3 → T.main.on s (.inr (x.φ e))) ∧
  (∀ e ∈ x.Γ.E, ∀ t : χ.Φ.longSides, BordersSide e t.1 → (T.rim t).on s (x.φ e))

variable {T} in
theorem Allows.two (w : T.Allows s x) : ∀ e ∈ x.Γ.E, Painting.IsInternal e → (tilde e).ncard = 2 → T.main.on s (.inl (x.φ e)) := w.1

variable {T} in
theorem Allows.three (w : T.Allows s x) : ∀ e ∈ x.Γ.E, Painting.IsInternal e → (tilde e).ncard = 3 → T.main.on s (.inr (x.φ e)) := w.2.1

variable {T} in
theorem Allows.long (w : T.Allows s x) : ∀ e ∈ x.Γ.E, ∀ t : χ.Φ.longSides, BordersSide e t.1 → (T.rim t).on s (x.φ e) := w.2.2

def accepted (A : Set (ColouredPainting χ)) : Family P (ColouredPainting χ) where
  on s x := x ∈ A ∧ T.Allows s x
  grow h g := ⟨g.1,fun _ a b c => T.main.grow h (g.2.two _ a b c),
    fun _ a b c => T.main.grow h (g.2.three _ a b c),
    fun _ a t b => (T.rim t).grow h (g.2.long _ a t b)⟩

def pull (f : Base P Q) : Palette Q χ := ⟨T.main.pull f,fun t => (T.rim t).pull f⟩

def board (s : P.Pt) (z : α) : Prop :=
  (T.main.on s (.inl z) ∧ z ∈ χ.Ω2.E) ∨
  (T.main.on s (.inr z) ∧ z ∈ χ.Ω3.E) ∨
  ∃ t, ∃ m : t ∈ χ.Φ.sides, z ∈ (χ.ΩS t).E ∧
    ∀ e : χ.Φ.isLong t, (T.rim ⟨t,m,e⟩).on s z

def supply : Family P α where
  on := T.board
  grow := by
    rintro s u z h (⟨a,b⟩|⟨a,b⟩|⟨t,m,n,p⟩)
    · exact Or.inl ⟨T.main.grow h a,b⟩
    · exact Or.inr (Or.inl ⟨T.main.grow h a,b⟩)
    exact Or.inr (Or.inr ⟨t,m,n,fun e => (T.rim _).grow h (p e)⟩)

theorem coloured (v : T.Allows s x) : colours T.supply s x := by
  intro e a
  rcases x.cases a with ⟨i,b,c⟩|⟨i,b,c⟩|⟨i,t,m,b,c⟩
  · exact Or.inl ⟨v.two e a i b,c⟩
  · exact Or.inr (Or.inl ⟨v.three e a i b,c⟩)
  exact Or.inr (Or.inr ⟨t,m,c,fun d => v.long e a ⟨t,m,d⟩ ⟨i,b⟩⟩)

end Palette

/-- Capacity of each possible long side and the price of all internal
labels. The latter is the outer induction parameter. -/
structure Account (T : Palette P χ) (d : O) where
  main : Meter T.main (insideRel χ) d
  slots : Slots P χ.Φ.longSides
  rim : ∀ t, Meter (T.rim t) (χ.ΩS t.1).le (slots.cost t)

variable {T : Palette P χ}

def Account.pull {Q : SCG.Upper.Frame j} (a : Account T d) (f : Base P Q) :
    Account (T.pull f) d := ⟨a.main.pull f,a.slots.pull f,fun t => (a.rim t).pull f⟩

def Account.level (a : Account T d) (_cap : IsCappedSurface S Shat) :=
  a.slots.costOf (difficulty Shat) (numCuffs S) χ.Φ.shortSides.ncard

theorem Account.level_small (a : Account T d) (cap : IsCappedSurface S Shat) :
    a.level cap < κo (j+6) := Slots.small _ _ _ _

theorem Account.level_named (a : Account T d) (cap : IsCappedSurface S Shat) (s : P.Pt) :
    Hull Λ (P.names s) (a.level cap) := Slots.named _ _ _ _ s

#print axioms Account.level_named

end Paint

end
end SCG.GMT
