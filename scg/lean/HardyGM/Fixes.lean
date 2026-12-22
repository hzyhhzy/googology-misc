import HardyGM.LowPrice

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

def Fixes (C : Roster P (ColouredPainting χ)) (hd : χ.IsDisjoint)
    (T : Roster P (Place χ)) (θ : ℕ) (test : TangleDatum cap χ → Prop) :=
  ∀ t z L s (D : TangleDatum cap χ), (C.part t z L).on s D.P → test D →
    ∃ K : RootedLocation D.P.Γ, K.Isolates D.tb θ D.ord D.𝒯 ∧ (T.part t z L).on s ⟨hd,D.P,K⟩

def Repair (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ)) (hd : χ.IsDisjoint)
    (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) (θ : ℕ) (test : TangleDatum cap χ → Prop) :=
  ∃ T, ReadyPlaces rot T M u₀ F ∧ Fixes C hd T θ test

theorem blank (d : TangleDatum cap χ) (a : ℕ) (l : a < d.rep) :
    ∃ A : RootedLocation d.P.Γ, A.Isolates d.tb (a+1) d.ord d.𝒯 := by
  have h : d.rep ≤ d.ord := (tangleRep_spec d.rad d.ord d.𝒯).1
  let E : RootedLocation d.P.Γ := ⟨∅,finite_empty,fun _ e => e.elim⟩
  refine ⟨E,?_,?_,l.trans_le h,fun _ e => e.elim⟩
  · simp [E,RootedLocation.seps]
  simp [E,RootedLocation.ord]


def offends (x : ColouredPainting χ) (n : ℕ) (mask : Set S → Prop)
    (d : TangleDatum cap χ) :=
  ∃ e ∈ x.Γ.E, GM19.Painting.IsInternal e ∧ mask e ∧
    d.NoInternalMatch x.Γ.E.ncard n (tilde e).ncard (x.φ e)

structure Five (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ)) (hd : χ.IsDisjoint)
    (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) (cap : IsCappedSurface S Shat)
    (x : ColouredPainting χ) (n B : ℕ) (ω : Set S → List α) (mask : Set S → Prop) : Prop where
  rep : Repair rot C hd M u₀ F (B+1) (repFlaw (cap := cap) (B+1))
  dist : ∀ a ≤ B, Repair rot C hd M u₀ F (a+1+1) (distanceFlaw (cap := cap) a)
  free : ∀ a ≤ B, Repair rot C hd M u₀ F (a+1) (freedomFlaw (cap := cap) a)
  side : ∀ t ∈ χ.Φ.longSides, Repair rot C hd M u₀ F (((ω t).length+1)*(n/2))
    (sideFlaw (cap := cap) t (n/2) (ω t))
  inside : ∀ e ∈ x.Γ.E, GM19.Painting.IsInternal e →
    Repair rot C hd M u₀ F (4*n*5^(2*x.Γ.E.ncard)+3)
      (fun d : TangleDatum cap χ => mask e ∧ internalFlaw x.Γ.E.ncard n (tilde e).ncard (x.φ e) d)

end PaintCost
#print axioms PaintCost.blank
end
end SCG.Hardy
