import GM.Rules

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

namespace Rules

theorem below (h : Rules) (a : O) (z : BeforeCost a) (j : ℕ) (l : O) :
    BeforeLevel a j l := by
  intro P S Shat α _ _ χ T d m cap u e v
  have : T2Space S := χ.isSurface.2.1
  have : T2Space Shat := cap.isSurface.2.1
  have w : BeforeLevel a j (m.level cap) := below h a z j (m.level cap)
  subst a
  refine separate m cap ?_
  intro i hd A g
  exact h.step (m := Separate.account i m) (cap := cap) u z w hd g
termination_by l
decreasing_by assumption

theorem run (h : Rules) (a : O) : AtCost a := by
  have z : BeforeCost a := fun b v => run h b
  intro j P S Shat α _ _ χ T d m cap u e
  exact h.below a z j (m.level cap + 1) m cap u e (Order.lt_succ _)
termination_by a
decreasing_by exact v

theorem paid (h : Rules) (m : Account T d) (cap : IsCappedSurface S Shat)
    (u : d < Λ) (g : Together A) :
    Paid (internal (cost cap d)) (T.accepted A) linear :=
  ticket_finite (h.run _ m cap u rfl A g) (visibleCost m.main cap u)

theorem sharp (h : Rules) (m : Meter T.main (insideRel χ) d) (cap : IsCappedSurface S Shat)
    (u : d < Ω₃) (y : ∀ t, Paid highCharge (T.rim t) (χ.ΩS t.1).le)
    (g : Together A) : Paid highCharge (T.accepted A) linear := by
  have z : BeforeCost Ω₃ := fun b _ => h.run b
  have v := reserve_sharp u (difficulty Shat)
  have e := internal_mono v.le
  rw [internal_top] at e
  exact z.bound m cap (u.trans Ω₃_lt_Λ) v (Visible.high P) e y g

#print axioms run
#print axioms sharp

end Rules

end Paint

end
end SCG.GMT
