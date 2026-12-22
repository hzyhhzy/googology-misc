import HardyGM.Discount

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

variable {U₁ : ℕ → Fare} {p₀ : O} {v₀ : Credit}

abbrev callAt (D : Wallet P χ) (A : Set (ColouredPainting χ))
    (W : Load) (τ : StepRate) (u : Amplifier) (ℓ : ℕ) (f : Base P Q) :=
  (visit (D.rosterFor A W) W τ u ℓ).pull f

def Forward (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (C : Roster P (ColouredPainting χ)) (N : P.Pt → ℕ) (ν : ℕ) :=
  ∀ v : Credit, ∀ k ≤ cutters ν,
    SmallerCuts cap rot C N v Rotated.blank k (sheets χ.Φ.V.ncard k)

def More (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ))
    (N : P.Pt → ℕ) (ν : ℕ) (x : ColouredPainting χ) :=
  ∀ v : Credit, SameCuts rot C N v Rotated.blank (cutters ν) (sheets χ.Φ.V.ncard (cutters ν)) ∧
    ∀ s ∈ χ.Φ.longSides, ∀ l, IsBorderLabels x s l →
      SideCuts rot C N v Rotated.blank (cutters ν) (sheets χ.Φ.V.ncard (cutters ν)) s l

omit [T2Space Shat] in
theorem Forward.cuts (h : Forward cap rot (callAt D₀ A₀ W τ u ℓ f₀) N ν)
    (cl : IsPaintingClass χ A₀) (v : B ≤ ν) :
    Cuts rot (callAt D₀ A₀ W τ u ℓ f₀) N v₀ cap B := by
  refine ⟨stable_visit (D₀.closed W cl) W τ u ℓ f₀,?_⟩
  intro b l
  refine SmallerCuts.local (cap := cap) (rot := rot) (C := callAt D₀ A₀ W τ u ℓ f₀)
    (M := N) (u₀ := v₀) (F := Rotated.blank) (n := lines b) (m := sheets χ.Φ.V.ncard (lines b))
    (h v₀ (lines b) ?_)
  have := cutters_cap ν
  unfold lines
  omega

omit [T2Space Shat] in
theorem Forward.exits (h : Forward cap rot (callAt D₀ A₀ W τ u ℓ f₀) N ν)
    (g : More rot (callAt D₀ A₀ W τ u ℓ f₀) N ν x)
    (cl : IsPaintingClass χ A₀) :
    Exits cap rot (callAt D₀ A₀ W τ u ℓ f₀) N v₀ x ν :=
  ⟨stable_visit (D₀.closed W cl) W τ u ℓ f₀,visit_kept D₀ W A₀ τ u ℓ f₀,h v₀ _ le_rfl,(g v₀).1,(g v₀).2⟩

def OpeningAt (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3) (D : Wallet P χ)
    (A : Set (ColouredPainting χ)) (W : Load) (τ : StepRate) (u : Amplifier)
    (M : P.Pt → ℕ) (γ : O) (triples : Bool) :=
  ∀ {Q : Upper.Frame (j+1)} (f : Base P Q) (N : Q.Pt → ℕ),
    (∀ s, M (f.atP s) ≤ N s) → (∀ s, j+2 ≤ N s) → Cargo f M N γ →
      let C := callAt D A W τ u 0 f
      Forward cap rot C N (radius (W.size 0)) ∧ ∀ v, NoTriple rot C N v triples

def Passing (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3) (D : Wallet P χ)
    (A : Set (ColouredPainting χ)) (W : Load) (τ : StepRate) (u : Amplifier)
    (M : P.Pt → ℕ) (d : ℕ) (γ : O) :=
  ∀ s p, (ledger (D.rosterFor A W)).on s p →
    ∀ {Q : Upper.Frame (j+1)} (f : Base (future s) Q) (N : Q.Pt → ℕ),
      (∀ t, carryTo M s (d+p.price) (f.atP t) ≤ N t) → (∀ t, j+2 ≤ N t) →
        Cargo f (carryTo M s (d+p.price)) N γ →
      let C := callAt (D.pull (forgetState s)) A W τ u p.time f
      let n := radius (W.size p.time)
      Forward cap rot C N n ∧ More rot C N n p.val

def Recover (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3) (D : Wallet P χ)
    (A : Set (ColouredPainting χ)) (hd : χ.IsDisjoint) (W : Load)
    (τ : StepRate) (u : Amplifier) (M : P.Pt → ℕ) (d : ℕ) (γ a : O)
    (triples : Bool) (F : ℕ → Fare) :=
  ∀ s p, (ledger (D.rosterFor A W)).on s p → ¬early cap (W.size 0) triples p.val →
    ∀ {Q : Upper.Frame (j+1)} (f : Base (future s) Q) (N : Q.Pt → ℕ),
      (∀ t, carryTo M s (d+p.price) (f.atP t) ≤ N t) → (∀ t, j+2 ≤ N t) →
        Cargo f (carryTo M s (d+p.price)) N γ →
      let G := D.pull (forgetState s)
      let C := callAt G A W τ u p.time f
      let n := radius (W.size p.time)
      ∀ b < reference triples (difficulty Shat) a,
        Shown Q N b (2*difficulty Shat+3) →
        Discounts (G.pull f) N (difficulty Shat) p.time p.val triples b →
        Interior cap rot C hd N (reserveAt W u τ p.time j b) (F n) p.val n triples

end PaintCost
#print axioms PaintCost.Forward.exits

end
end SCG.Hardy
