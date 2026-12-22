import HardyGM.Travel
import GraphMinor.GM19.CapModel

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


variable {A₀ : Set (ColouredPainting χ)} {a b d₁ d₂ : O} {i₀ r₀ : ℕ}
  {u : Amplifier} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

variable {D₀ : Wallet P χ} {L₀ : Slots P χ.Φ.longSides}
  {ℓ : ℕ}

variable {b₁ : Charge}

def extra (triples : Bool) : ℕ := if triples then 2 else 1
def mass (j d g v : ℕ) := 16*(j+d+g+v+4)

structure Scene (cap : IsCappedSurface S Shat) (χ : ColourScheme S α) (W : Load)
    (j d : ℕ) (triples : Bool) : Prop where
  ready : mass j d (difficulty Shat) χ.Φ.V.ncard ≤ W.size 0
  genus : W.genus = difficulty Shat
  cuffs : W.cuffs = numCuffs S + extra triples
  positive : 0 < W.floor

omit [T2Space Shat] in
theorem Scene.model (a : Scene cap χ W j d triples) :
    ∃ m n r, m ≤ W.size 0 ∧ n ≤ W.size 0 ∧ r ≤ W.size 0 ∧ Nonempty (S ≃ₜ SurfaceModel m n r) := by
  obtain ⟨m,n,r,⟨e⟩⟩ := GraphMinor.Surface.classification S χ.isSurface χ.connected
  have h : Nonempty (Shat ≃ₜ SurfaceModel m n 0) :=
    capModel m n r Shat (cap.ofHomeo e.symm)
  have b := difficulty_eq h.some
  have c : (GraphMinor.Surface.cuffs S).ncard = r := GraphMinor.GM17.ncard_cuffs_of_homeo e
  have y := (perimeter χ.isSurface χ.Φ).1
  have w := a.ready
  unfold mass at w
  exact ⟨m,n,r,by omega,by omega,by omega,⟨e⟩⟩

omit [T2Space S] [T2Space Shat] in
theorem Scene.vertices (a : Scene cap χ W j d triples) : χ.Φ.V.ncard ≤ W.size 0 := by
  have w := a.ready
  unfold mass at w
  omega

omit [T2Space S] [T2Space Shat] in
theorem Scene.edge (a : Scene cap χ W j d triples) : 0 < W.cuffs := by
  rw [a.cuffs]
  unfold extra
  split <;> omega

omit [T2Space S] [T2Space Shat] in
theorem cap_rank (cap : IsCappedSurface S Shat) (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) :
    difficulty Shat = 4*a₀+2*b₀ := by
  have h : Nonempty (Shat ≃ₜ SurfaceModel a₀ b₀ 0) :=
    capModel a₀ b₀ c₀ Shat (cap.ofHomeo e.symm)
  exact difficulty_eq h.some

omit [T2Space S] [T2Space Shat] in
theorem stable_visit (h : stable C) (W : Load) (τ : StepRate) (u : Amplifier) (ℓ : ℕ)
    (f : Base P Q) : stable ((visit C W τ u ℓ).pull f) := by
  rintro t z L s x y ⟨a,b,c,g,l⟩ e
  exact ⟨a,b,c,h _ _ _ _ _ _ g e,l⟩

omit [T2Space S] [T2Space Shat] in
theorem visit_kept (D : Wallet P χ) (W : Load) (A : Set (ColouredPainting χ))
    (τ : StepRate) (u : Amplifier) (ℓ : ℕ) (f : Base P Q) :
    let B := (visit (D.rosterFor A W) W τ u ℓ).pull f
    Included B (kept B) := by
  intro B t z L s x k
  refine ⟨k,?_⟩
  obtain ⟨_,_,_,b,_⟩ := k
  exact b.2.2.2.2

end PaintCost
#print axioms PaintCost.Scene.model
#print axioms PaintCost.cap_rank

end
end SCG.Hardy
