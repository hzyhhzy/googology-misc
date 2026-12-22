import HardyGM.ResidualClass

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice Set
variable [T2Space S] [T2Space Shat] {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

open GraphMinor.GM10
variable {B : ℕ} {ω : Set S → List α}
  {test : TangleDatum cap χ → Prop}

variable {mask : Set S → Prop}

open Rates
variable {a₀ b₀ c₀ : ℕ} {triples : Bool} {y : ColouredPainting χ}
  {U' : Fare} {C₀ : Roster P (ColouredPainting χ)}

variable {A₁ A₂ : Amplifier} {F' Z : ℕ → Fare}
  {τ : StepRate} {W W' : Load} {ν : ℕ}

variable [Nonempty α]

structure Cuts (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ))
    (M : P.Pt → ℕ) (u₀ : Credit) (cap : IsCappedSurface S Shat) (B : ℕ) : Prop where
  closed : stable C
  small : ∀ b ≤ B, Local cap rot C M u₀ Rotated.blank (lines b) (sheets χ.Φ.V.ncard (lines b))

theorem Charges.cuts (r : Charges F' Z A₁ τ) (e : S ≃ₜ SurfaceModel a₀ b₀ c₀)
    (ha : a₀ ≤ ν) (hb : b₀ ≤ ν) (hc : c₀ ≤ ν) (hv : χ.Φ.V.ncard ≤ ν) (l : B ≤ ν)
    (a : Cuts rot C M u₀ cap B) : Below rot C M u₀ (Z ν) cap B := by
  intro b k
  have h := Nat.le_add_right ν (lines b)
  obtain ⟨g⟩ := catalogue e (ha.trans h) (hb.trans h) (hc.trans h) (hv.trans h)
    (Nat.le_add_left (lines b) _)
  exact fun {k' Q} f => Check.more (C := (kept C).filter (fun x => ¬Wide cap b x)) (R := rot.flex)
    (PaintCost.low a.closed g (a.small b k)) (r.low hv (k.trans l)) f

def NoTriple (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ)) (M : P.Pt → ℕ)
    (u₀ : Credit) (triples : Bool) :=
  triples = true → Check ((kept C).filter (fun y => ¬(trios y).Nonempty)) rot.flex M u₀ Rotated.blank

theorem Charges.first (r : Charges F' Z A₁ τ) (e : S ≃ₜ SurfaceModel a₀ b₀ c₀)
    (ha : a₀ ≤ ν) (hb : b₀ ≤ ν) (hc : c₀ ≤ ν) (hv : χ.Φ.V.ncard ≤ ν)
    (l : stageBound m 0 ≤ ν)
    (a : Cuts rot C M u₀ cap (stageBound m 0))
    (b : NoTriple rot C M u₀ triples) :
    Check ((kept C).filter (early cap m triples)) rot.flex M u₀ (ceiling A₁ ν) := by
  let D := (kept C).filter (fun x => ¬Wide cap (stageBound m 0) x)
  let E := (kept C).filter (fun y => triples = true ∧ ¬(trios y).Nonempty)
  have t : Check E rot.flex M u₀ Rotated.blank := by
    by_cases g : triples = true
    · exact Check.sub (C := (kept C).filter (fun y => ¬(trios y).Nonempty)) (C' := E)
        (R := rot.flex) (b g) (fun _ _ _ _ _ w => ⟨w.1,w.2.2⟩)
    exact Check.empty (C := E) (fun _ _ _ _ _ w => g w.2.1)
  refine fun {k Q} f => Check.more (C := (kept C).filter (early cap m triples))
    (R := rot.flex) ?_ (r.finish ν) f
  exact Check.split (C := D) (C' := E) (D := (kept C).filter (early cap m triples))
    (R := rot.flex) (r.cuts e ha hb hc hv l a _ le_rfl) (Check.more t (r.zero ν))
    (fun _ _ _ _ _ i => Or.imp (fun g => ⟨i.1,g⟩) (fun g => ⟨i.1,g⟩) i.2)


theorem Charges.rest (r : Charges F' Z A₁ τ) (e : S ≃ₜ SurfaceModel a₀ b₀ c₀)
    (ha : a₀ ≤ m) (hb : b₀ ≤ m) (hc : c₀ ≤ m) (mν : m ≤ ν) (hv : χ.Φ.V.ncard ≤ ν)
    (te : x.Γ.E.ncard ≤ ν) (l : withTriples m x.Γ.E.ncard ≤ ν)
    (b : ¬early cap m triples x) (p : Protected C x triples)
    (y : Supply C M u₀)
    (lo : Cuts rot C M u₀ cap (withTriples m x.Γ.E.ncard))
    (hi : Trials rot C hd M u₀ (F' ν) cap x (withTriples m x.Γ.E.ncard) triples) :
    Check (kept (reduced C rot cap m triples x)) rot.flex M u₀ (ceiling A₁ ν) := by
  let D := reduced C rot cap m triples x
  have k : Included D C := fun _ _ _ _ _ e => e.1
  have z : Below rot C M u₀ (Z ν) cap (withTriples m x.Γ.E.ncard) :=
    r.cuts e (ha.trans mν) (hb.trans mν) (hc.trans mν) hv l lo
  refine fun {k' Q} f => Check.more (C := kept D) (R := rot.flex) ?_ (r.finish ν) f
  exact rear (C := D) hd cap e ha hb hc (separated e ha hb b p) (y.sub k) le_rfl
    (z.sub k) (hi.sub k) (fun _ w => r.high hv te (w.trans l))

end PaintCost
#print axioms PaintCost.Charges.rest
#print axioms PaintCost.Charges.first

end
end SCG.Hardy
