import HardyGM.HighPrice
import HardyGM.Ceiling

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
variable {T' : ℕ → Fare} {A' V' X' : ℕ → ℕ}

theorem high_uniform (h : Costs.Uniform T') (v : Tame V') (t : Tame A') (x : Tame X') :
    Costs.Uniform (fun p => highFee (T' p) (V' p) (A' p) (X' p)) :=
  settled_uniform (join_uniform h ((((Tame.const 1).add ((Tame.const 2).mul
    (x.add (Tame.const 1)))).add v).add t)) (x.add (Tame.const 1))

theorem peak_low (h : Costs.Uniform T') :
    ∃ u : Amplifier, ∀ {n a b c d}, a ≤ n → b ≤ n → c ≤ n → d ≤ n →
      FitsFee (lowFee (T' a) b c d) (ceiling u n) :=
  ceiling_four (fun a b c d => lowFee (T' a) b c d)
    (fun i => low_uniform (h.compose i))

theorem peak_high (h : Costs.Uniform T') :
    ∃ u : Amplifier, ∀ {n a b c d}, a ≤ n → b ≤ n → c ≤ n → d ≤ n →
      FitsFee (highFee (T' a) b c d) (ceiling u n) :=
  ceiling_four (fun a b c d => highFee (T' a) b c d)
    (fun i => high_uniform (h.compose i))

def withTriples (m t : ℕ) := 3*stageBound m t

theorem withTriples_tame (u : Tame A') (v : Tame V') :
    Tame (fun p => withTriples (A' p) (V' p)) :=
  (Tame.const 3).mul ((tower_tame commonHeight).comp (u.add v))

end PaintCost
#print axioms PaintCost.peak_high
#print axioms PaintCost.peak_low

end
end SCG.Hardy
