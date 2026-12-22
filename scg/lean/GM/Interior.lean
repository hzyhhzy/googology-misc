import GM.Orientation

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

variable {T : Palette P χ} {a b l : O}

abbrev cost (_cap : IsCappedSurface S Shat) (d : O) := reserve (difficulty Shat) d

/-- The outer assertion quantifies over all finite frame levels.
Extra levels can be introduced when the internal counter decreases. -/
def AtCost (a : O) : Prop :=
  ∀ {j : ℕ} {P : SCG.Upper.Frame j} {S Shat α : Type} [TopologicalSpace S]
    [TopologicalSpace Shat] {χ : ColourScheme S α} {T : Palette P χ} {d : O},
    ∀ (m : Account T d) (cap : IsCappedSurface S Shat), d < Λ → cost cap d = a →
      Solved m cap (internal a)

def BeforeCost (a : O) := ∀ b < a, AtCost b

def BeforeLevel (a : O) (j : ℕ) (l : O) : Prop :=
  ∀ {P : SCG.Upper.Frame j} {S Shat α : Type} [TopologicalSpace S]
    [TopologicalSpace Shat] {χ : ColourScheme S α} {T : Palette P χ} {d : O},
    ∀ (m : Account T d) (cap : IsCappedSurface S Shat), d < Λ → cost cap d = a →
      m.level cap < l → Solved m cap (internal a)

theorem visibleCost (m : Meter T.main (insideRel χ) d) (cap : IsCappedSurface S Shat)
    (h : d < Λ) : Visible (internal (cost cap d)) P :=
  internal_vis (fun s => reserve_name _ (m.ctrl s)) (reserve_lt h _)

theorem BeforeLevel.imported (p : BeforeLevel a j l) {f : Base P Q}
    (h : Imports f (ticket (internal a) j l)) (m : Account T d)
    (cap : IsCappedSurface S Shat) (u : d < Λ) (e : cost cap d = a) (v : m.level cap < l)
    {A : Set (ColouredPainting χ)} (g : Together A) :
    Light ((T.pull f).accepted A) linear :=
  h.earlier v (p m cap u e v A g)

theorem BeforeCost.solve (p : BeforeCost a) (m : Account T d)
    (cap : IsCappedSurface S Shat) (u : d < Λ) (e : cost cap d < a)
    {A : Set (ColouredPainting χ)} (g : Together A) :
    Paid (internal (cost cap d)) (T.accepted A) linear :=
  ticket_finite (p _ e m cap u rfl A g) (visibleCost m.main cap u)

def Palette.outside (T : Palette P χ) :=
  SCG.Upper.union (C := fun _ : χ.Φ.longSides => α) T.rim

abbrev outsideRel (χ : ColourScheme S α) :=
  samePart (C := fun _ : χ.Φ.longSides => α) (fun t => (χ.ΩS t.val).le)

theorem outside_paid (v : Visible b0 P) (y : ∀ t, Paid b0 (T.rim t) (χ.ΩS t.1).le) :
    Paid b0 T.outside (outsideRel χ) := by
  have : Finite χ.Φ.longSides := χ.Φ.finite_longSides.to_subtype
  exact Paid.sigma v y

theorem light_account (m : Meter T.main (insideRel χ) d) {f : Base P Q}
    (e : Light (T.outside.pull f) (outsideRel χ)) : Nonempty (Account (T.pull f) d) := by
  let _ := χ.Φ.finite_longSides.fintype
  let B := Slots.start (I := χ.Φ.longSides) Q (fun _ => κo k)
    (fun _ => ⟨level_lt (Nat.lt_succ_self _),fun _ => Hull.cardinal (Ω_pos _) _⟩)
  refine ⟨m.pull f,B,fun t => ?_⟩
  exact (Meter.ofLight e).map (fun x => ⟨t,x⟩) (fun _ _ h => h)
    (by intro _ _ _ _ _ h; cases h; assumption)

/-- Reprice arbitrary new boundary labels without changing the internal
counter. The price used for these labels may be above the conclusion
of the smaller outer induction call. -/
theorem BeforeCost.bound (p : BeforeCost a) (m : Meter T.main (insideRel χ) d)
    (cap : IsCappedSurface S Shat) (u : d < Λ) (e : cost cap d < a)
    (v : Visible b0 P) (w : (internal (cost cap d)).start ≤ b0.start)
    (y : ∀ t, Paid b0 (T.rim t) (χ.ΩS t.1).le)
    {A : Set (ColouredPainting χ)} (g : Together A) :
    Paid b0 (T.accepted A) linear := by
  apply (outside_paid v y).withLight
  intro Q f h
  obtain ⟨n⟩ := light_account m h
  exact (p.solve n cap u e g).change (v.pull f) w

#print axioms BeforeCost.bound
#print axioms BeforeLevel.imported

end Paint

end
end SCG.GMT
