import GM.GoodPlaces
import GM.FiniteChoice
import GraphMinor.GM19.Section9e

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

variable {n : ℕ} {πL : Place χ → List S} {X Y : Place χ}
  {x y : Labelled χ β}
open Topology

def SubMatch (πL : Place χ → List S) (X Y : Place χ) :=
  ∃ σv σe, IsSubInflationIn X.P.Γ X.L.M Y.P.Γ σv σe ∧
      (∀ v ∈ X.L.M.vertexSet, σv v ⊆ Y.L.M.vertexSet) ∧
      (∀ e ∈ X.L.M.edgeSet, σe e ∈ Y.L.M.edgeSet ∧
        χ.unionLE (X.P.φ e) (Y.P.φ (σe e))) ∧
      (πL X).length = (πL Y).length ∧
      ∀ (h : ℕ) (_ : h < (πL X).length) (_ : h < (πL Y).length),
        (πL Y)[h] ∈ σv (πL X)[h]

def Listed (πL : Place χ → List S) (n : ℕ) (X : Place χ) :=
  (πL X).length ≤ n ∧ ∀ A ∈ X.L.arms, ∀ v ∈ A.π, v ∈ πL X

namespace ArmCodes

abbrev Code (n : ℕ) := {c : List (Fin (n+1)) // c.length ≤ n}

def toFin (n i : ℕ) : Fin (n+1) := ⟨min i n, by omega⟩

def code (n : ℕ) (l : List S) (w : List S) : Code n :=
  ⟨(w.map fun v ↦ toFin n (l.idxOf v)).take n, List.length_take_le _ _⟩

def matchArms (Ω : QuasiOrder β) (πL : Place χ → List S) (n : ℕ)
    (x y : Labelled χ β) : Prop :=
  ∃ τ : Arm x.place.P.Γ → Arm y.place.P.Γ,
    (∀ A ∈ x.place.L.arms, τ A ∈ y.place.L.arms) ∧ InjOn τ x.place.L.arms ∧
    (∀ A ∈ x.place.L.arms, code n (πL x.place) A.π = code n (πL y.place) (τ A).π) ∧
    ∀ A ∈ x.place.L.arms, Ω.le (x.label A) (y.label (τ A))

theorem pay (h : ArmOrder b0 Ω Z) (πL : Place χ → List S) (n : ℕ) :
    Paid b0 (labelled L Z) (matchArms Ω πL n) := by
  have : Finite (Code n) := (List.finite_length_le (Fin (n+1)) n).to_subtype
  have t := Paid.finite h.cost.vis (allOf P (Code n)) Eq (fun _ => rfl)
  let A := fun x : Labelled χ β => ↥x.place.L.arms
  let _ : ∀ x, Fintype (A x) := fun x => x.place.L.finite_arms.fintype
  refine (t.product h.cost).bag A
    (fun x i => (code n (πL x.place) i.val.π,x.label i.val))
    (fun _ _ e i => ⟨trivial,e.2 i.val i.property⟩) ?_
  intro s x y _ _ f hf e
  let τ := fun z : Arm x.place.P.Γ => if p : z ∈ x.place.L.arms then
      (f ⟨z,p⟩).val else Arm.top _
  have w : ∀ z (p : z ∈ x.place.L.arms), τ z = (f ⟨z,p⟩).val :=
    fun _ p => dite_eq_left p
  refine ⟨τ,?_,?_,?_,?_⟩
  · intro z p
    rw [w z p]
    exact (f ⟨z,p⟩).property
  · intro a ha b hb g
    rw [w a ha,w b hb] at g
    exact congrArg Subtype.val (hf (Subtype.ext g))
  · intro z p
    rw [w z p]
    exact (e ⟨z,p⟩).1
  intro z p
  rw [w z p]
  exact (e ⟨z,p⟩).2

#print axioms pay
end ArmCodes

end Paint

end
end SCG.GMT
