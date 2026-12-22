import HardyGM.AgainstThree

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

def Trials (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ)) (hd : χ.IsDisjoint)
    (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) (cap : IsCappedSurface S Shat)
    (x : ColouredPainting χ) (limit : ℕ) (triples : Bool) :=
  ∀ n, 8 ≤ n → Even n → 5^(2*x.Γ.E.ncard+2)*n ≤ limit →
    ∀ ω : Set S → List α, (∀ side ∈ χ.Φ.longSides, IsBorderLabels x side (ω side)) →
      (∀ side ∈ χ.Φ.longSides, (ω side).length ≤ x.Γ.E.ncard) →
      Five rot C hd M u₀ F cap x n (5^(2*x.Γ.E.ncard+2)*n) ω (need triples)

def Below (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ))
    (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) (cap : IsCappedSurface S Shat) (limit : ℕ) :=
  ∀ v ≤ limit, Check ((kept C).filter (fun x => ¬Wide cap v x)) rot.flex M u₀ F

structure Away (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ))
    (x : ColouredPainting χ) (triples : Bool) : Prop where
  first : rot.Firm x
  rest : ∀ t z L s y, (C.part t z L).on s y →
    Together {x,y} ∧ ¬rot.flex x y ∧ compatible triples x y ∧ rot.Firm y

theorem rear (hd : χ.IsDisjoint) (cap : IsCappedSurface S Shat)
    (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (ha : a₀ ≤ m) (hb : b₀ ≤ m) (hc : c₀ ≤ m)
    (q : Away rot C x triples) (y : Supply C M u₀)
    (r : withTriples m x.Γ.E.ncard ≤ B)
    (lo : Below rot C M u₀ G cap B)
    (hi : Trials rot C hd M u₀ F cap x B triples)
    (bound : ∀ v ≤ B, FitsFee (highFee F χ.Φ.V.ncard x.Γ.E.ncard v) U') :
    Check (kept C) rot.flex M u₀ (Costs.choice U' G) := by
  obtain ⟨n,ω,a,b,w,z,g,k⟩ := again triples cap e ha hb hc x
  let v := 5^(2*x.Γ.E.ncard+2)*n
  have t : v ≤ B := w.trans r
  have f : Check ((kept C).filter (Wide cap v)) rot.flex M u₀
      (highFee F χ.Φ.V.ncard x.Γ.E.ncard v) := by
    refine fun {k' Q} u => (hi n a b t ω z g).high a b z rfl y ?_ ?_ u
    · intro t z L s d m
      obtain ⟨g,l,c,_⟩ := q.rest _ _ _ _ _ m
      exact k d g (fun i => l (q.first _ (rot.of_infl i))) c
    exact fun _ _ _ _ _ m => (q.rest _ _ _ _ _ m).2.2.2
  refine fun {k' Q} u => Check.split (C := (kept C).filter (Wide cap v))
    (C' := (kept C).filter (fun x => ¬Wide cap v x)) (D := kept C) (R := rot.flex)
    (Check.more f (bound v t)) (lo v t) ?_ u
  intro t z L s x m
  exact (em (Wide cap v x)).imp (fun h => ⟨m,h⟩) (fun h => ⟨m,h⟩)

end PaintCost
#print axioms PaintCost.rear

end
end SCG.Hardy
