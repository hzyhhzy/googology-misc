import GM.PinStep
import GM.PinTag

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

theorem add (N n g k : ℕ) (ih : Earlier N n) : Case N (n+1) g k := by
  induction g using Nat.strong_induction_on generalizing k with | ind g hg =>
  induction k using Nat.strong_induction_on with | ind k hk =>
  intro j P S Shat α _ _ χ T v A cap len dg cs o b z r c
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
    have ph : Stage cap (Separate.adjust i T) (classOf (f.map '' A))
        (Separate.move q :: v.map Separate.move) N := by
      refine ⟨?_,?_,o,b.tag i,k₀,v₀.close,(c.tag i).close⟩
      · intro g' e k'
        rw [List.length_cons, List.length_map, eq]
        exact hg g' e k'
      intro k' e
      rw [List.length_cons, List.length_map, eq]
      exact hk k' e
    have p := step (Separate.apart χ w) ph (by rw [List.length_map,eq]; exact ih)
    refine p.rename (f := f.map) ?_ (fun _ _ _ _ _ u => Separate.back i u)
    exact fun _ _ u => ⟨in_class (mem_image_of_mem _ u.1),Separate.allowed i u.2⟩


theorem all (N n : ℕ) : Earlier N n := by
  induction n with
  | zero =>
    intro g k j P S Shat α _ _ χ T v A cap len _ _ o b z r _
    have eq : v = [] := List.length_eq_zero_iff.mp len
    subst v
    exact b.initial.paid cap o z r b.funded.rim
  | succ n ih => exact fun g k => add N n g k ih

/-- A finite list of bounded-occurrence markers can be removed before
assessing the cost of the internal alphabet. -/
theorem paid (cap : IsCappedSurface S Shat) (o : IsOrientableSurface S)
    (b : Budget T v) (z : Together A) (r : Protected A) (c : Scarce A N v) :
    Paid highCharge (T.accepted A) linear :=
  all N v.length _ _ cap rfl rfl rfl o b z r c

#print axioms paid

end Pins

end Paint

end
end SCG.GMT
