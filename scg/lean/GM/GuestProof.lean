import GM.GuestStep
import GM.GuestOrientation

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

theorem add (N n g k : ℕ) (ih : Earlier N n) : Case N (n+1) g k := by
  induction g using Nat.strong_induction_on generalizing k with | ind g hg =>
  induction k using Nat.strong_induction_on with | ind k hk =>
  intro j P S Shat α _ _ χ T v A cap len dg cs rot b r c
  by_cases o : IsOrientableSurface S
  · exact orientable cap o.some b r c
  have z : Together A := Or.inl o
  subst g k
  cases v with
  | nil => simp at len
  | cons q v =>
    have eq : v.length = n := Nat.succ.inj len
    have : T2Space S := χ.isSurface.2.1
    have : T2Space Shat := cap.isSurface.2.1
    obtain ⟨i,w⟩ := Set.countable_iff_exists_injOn.mp χ.Φ.finite_sides.countable
    let f := Separate.mark χ i
    have v₀ : Protected (f.map '' A) := by
      rintro _ ⟨x,u,rfl⟩
      exact r _ u
    have k₀ := (z.map f).closed
    have ph : Stage (Pivot.tag (χ := χ) rot i) cap (Separate.adjust i T) (classOf (f.map '' A))
        (Separate.move q :: v.map Separate.move) N := by
      refine ⟨?_,?_,b.tag i,k₀,v₀.close,(c.tag i).close⟩
      · intro g' e k'
        rw [List.length_cons, List.length_map, eq]
        exact hg g' e k'
      intro k' e
      rw [List.length_cons, List.length_map, eq]
      exact hk k' e
    have p := step (Separate.apart χ w) ph (by rw [List.length_map,eq]; exact ih)
    refine p.rename (f := f.map) ?_ (fun _ _ _ _ _ u => from_map (tag_ext (χ := χ) rot i) u)
    exact fun _ _ u => ⟨in_class (mem_image_of_mem _ u.1),Separate.allowed i u.2⟩


theorem all (N n : ℕ) : Earlier N n := by
  induction n with
  | zero =>
    intro g k j P S Shat α _ _ χ T v A cap len _ _ rot b r _
    have eq : v = [] := List.length_eq_zero_iff.mp len
    subst v
    exact Pivot.paid b.toBudget.initial cap b.room b.mobile₀ r b.funded.rim
  | succ n ih => exact fun g k => add N n g k ih

/-- At the critical price one may leave a bounded number of exceptions
out of the action, even when the supporting surface is nonorientable. -/
theorem paid (cap : IsCappedSurface S Shat) (b : Access rot T v)
    (r : Protected A) (c : Scarce A N v) :
    Paid highCharge (T.accepted A) rot.flex :=
  all N v.length _ _ cap rfl rfl rfl rot b r c

#print axioms paid

end Pivot.Guests

end Paint

end
end SCG.GMT
