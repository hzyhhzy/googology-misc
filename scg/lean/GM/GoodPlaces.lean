import GM.PaintTangles
import GraphMinor.GM19.Section15a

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

/-- A useful family of locations carries both the comparison of arbitrarily
many labels and the quantitative estimate for currently legal labels. -/
structure Good (b0 : Charge) (L : Family P (Place χ)) : Prop where
  static : IsWellBehavedPlaces (support L)
  cost : Priced b0 L

theorem Good.sub (h : Good b0 L) (e : ∀ s x, L₁.on s x → L.on s x) : Good b0 L₁ :=
  ⟨IsWellBehavedPlaces.mono h.static (by rintro x ⟨s,a⟩; exact ⟨s,e _ _ a⟩),Priced.sub h.cost e⟩

theorem Good.pull (h : Good b0 L) (f : Base P Q) : Good b0 (L.pull f) :=
  ⟨IsWellBehavedPlaces.mono h.static (by rintro x ⟨s,a⟩; exact ⟨f.atP s,a⟩),Priced.pull h.cost f⟩

theorem Good.plus [T2Space S] (h : Good b0 L₁) (g : Good b0 L₂) : Good b0 (Paint.plus L₁ L₂) := by
  refine ⟨IsWellBehavedPlaces.mono (IsWellBehavedPlaces.union h.static g.static) ?_,Priced.plus h.cost g.cost⟩
  rintro x ⟨s,d⟩
  exact Or.imp (fun a => ⟨s,a⟩) (fun a => ⟨s,a⟩) d

def join (A : I → Family P (Place χ)) : Family P (Place χ) where
  on s x := ∃ i, (A i).on s x
  grow h a := by obtain ⟨i,b⟩ := a; exact ⟨i,(A i).grow h b⟩

theorem Good.join [T2Space S] [Finite I] {A : I → Family P (Place χ)} (g : ∀ i, Good b0 (A i)) :
    Good b0 (Paint.join A) := by
  refine ⟨?_,?_⟩
  · apply IsWellBehavedPlaces.mono (IsWellBehavedPlaces.iUnion (C := fun i => support (A i))
      (fun i => (g i).static))
    rintro x ⟨s,i,h⟩
    exact mem_iUnion.mpr ⟨i,s,h⟩
  intro _ _ f β Ω Z z
  have u := Paid.sigma (C := fun _ : I => Labelled χ β)
    (U := fun i => labelled ((A i).pull f) Z) (T := fun _ => outline Ω)
    z.cost.vis (fun i => (g i).cost f Ω Z z)
  refine u.represent (fun x p => p.2 = x) ?_ ?_
  · rintro s x ⟨⟨i,h⟩,m⟩
    exact ⟨⟨i,x⟩,⟨h,m⟩,rfl⟩
  rintro _ _ a b rfl rfl e
  cases e
  assumption

theorem Good.empty : Good b0 (Layers.empty P (Place χ)) := by
  constructor
  · intro _ _ _ x h
    exact ((h 0).choose_spec).elim
  intro _ _ f β Ω Z z
  exact Paid.vacuous z.cost.vis _ (fun _ _ e => e.1)

def fromSet (P : SCG.Upper.Frame j) (A : Set I) : Family P I where
  on _ x := x ∈ A
  grow _ a := a

#print axioms Good.join

end Paint

end
end SCG.GMT
