import GM.Tangles
import GraphMinor.GM19.Section9d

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

/-- An arm label must be legal in the scheme, and must be available at this
state of the rank estimate. -/
structure ArmOrder (b0 : Charge) (Ω : QuasiOrder β) (Z : Family P β) : Prop where
  global : Ω.IsWQO
  valid : ∀ s x, Z.on s x → x ∈ Ω.E
  cost : Paid b0 Z Ω.le

structure Labelled (χ : ColourScheme S α) (β : Type) where
  place : Place χ
  label : Arm place.P.Γ → β

def outline (Ω : QuasiOrder β) (x y : Labelled χ β) :=
  ∃ τ, IsOutline x.place y.place τ ∧ ∀ A ∈ x.place.L.arms, Ω.le (x.label A) (y.label (τ A))

def labelled (L : Family P (Place χ)) (Z : Family P β) : Family P (Labelled χ β) where
  on s x := L.on s x.place ∧ ∀ A ∈ x.place.L.arms, Z.on s (x.label A)
  grow h a := ⟨L.grow h a.1,fun A m => Z.grow h (a.2 A m)⟩

/-- Quantitative counterpart of being a well-behaved set of places
in GM XIX. The same bound must work with extra arm labels. -/
def Priced (b0 : Charge) (L : Family P (Place χ)) : Prop :=
  ∀ {k} {Q : SCG.Upper.Frame k} (f : Base P Q) {β : Type} (Ω : QuasiOrder β)
    (Z : Family Q β), ArmOrder b0 Ω Z → Paid b0 (labelled (L.pull f) Z) (outline Ω)

theorem Priced.pull (h : Priced b0 L) (f : Base P Q) : Priced b0 (L.pull f) := by
  intro _ _ g _ Ω Z z
  exact h (f.thenBase g) Ω Z z

theorem Priced.sub (h : Priced b0 L) (u : ∀ s x, L₁.on s x → L.on s x) :
    Priced b0 L₁ := by
  intro _ _ f _ Ω Z z
  exact (h f Ω Z z).sub (fun _ _ d => ⟨u _ _ d.1,d.2⟩)

def plus (L₁ L₂ : Family P (Place χ)) : Family P (Place χ) where
  on s x := L₁.on s x ∨ L₂.on s x
  grow e a := a.imp (L₁.grow e) (L₂.grow e)

theorem Priced.plus (h : Priced b0 L₁) (g : Priced b0 L₂) :
    Priced b0 (Paint.plus L₁ L₂) := by
  intro _ _ f _ Ω Z z
  exact fixed_union (h f Ω Z z) (g f Ω Z z)
    (fun _ _ a => Or.imp (fun e => ⟨e,a.2⟩) (fun e => ⟨e,a.2⟩) a.1)

abbrev Mark := Set (Set (ℕ × ℕ))

def tagged {Φ : Type} (Z : Family P Φ) (θ : ℕ) : Family P (Φ × Mark) where
  on s x := Z.on s x.1 ∧ x.2 ∈ patternBox θ
  grow e a := ⟨Z.grow e a.1,a.2⟩

theorem tag_arm {Φ : Type} [Preorder Φ] [WellQuasiOrderedLE Φ] {Z : Family P Φ}
    (z : Paid b0 Z (· ≤ ·)) (θ : ℕ) : ArmOrder b0 (taggedOrder Φ θ) (tagged Z θ) := by
  refine ⟨isWQO_taggedOrder Φ θ,fun _ _ a => a.2,?_⟩
  have : Finite (patternBox θ) := (finite_patternBox θ).to_subtype
  have t := Paid.finite z.vis (allOf P (patternBox θ)) Eq (fun _ => rfl)
  refine (z.product t).represent (fun x y => x.1 = y.1 ∧ x.2 = y.2.val) ?_ ?_
  · intro s x h
    exact ⟨(x.1,⟨x.2,h.2⟩),⟨h.1,trivial⟩,rfl,rfl⟩
  rintro x y v w ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  exact ⟨a.symm ▸ c.symm ▸ e,b.trans ((congrArg Subtype.val f).trans d.symm)⟩

#print axioms tag_arm
#print axioms Priced.plus

end Paint

end
end SCG.GMT
