import HardyGM.LocalFee
import HardyGM.PageOrient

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
variable {m : ℕ}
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

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {L' : Slots P χ'.Φ.longSides} {L₁ : Slots P χ.Φ.longSides}

variable {v : List (α ⊕ α)} {v' : List (β ⊕ β)} {q' : α ⊕ α}
  {v₀ : Credit} {fixed : Bool} {rot' : Pivot χ'.Ω3}

open Pins
variable {N₀ : ℕ} {G₀ : ℕ → ℕ → Prop}

open Rotated
variable {F₁ F₂ : Fare}

namespace Within

def query (n : ℕ) : ℕ := sliceSize (branches n) (sheets n (branches n)) (probe n)

theorem query_tame : Tame query :=
  ((((probe_tame.add branches_tame).mul (sheets_tame Tame.var branches_tame)).add probe_tame).add
    (Tame.const 1))

theorem branches_mono : Monotone branches := by
  intro a b h
  have t : threshold a ≤ threshold b := max_le_max (radius_mono h) (barrier_mono h)
  have v := Nat.succ_le_succ t
  exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left 8 (Nat.mul_le_mul v v))

theorem query_le (v : ν ≤ m) (u : k ≤ branches m) (w : d ≤ probe n) (h : m ≤ n) :
    sliceSize k (sheets ν k) d ≤ query n :=
  let b := u.trans (branches_mono h)
  Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add w b)
    (sheets_mono (v.trans h) b)) w)

theorem sparse (a : Within F G (query n)) (v : ν ≤ m) (h : m ≤ n)
    (H : Fare) (t : ℕ) : Within (sparseFee F H t ν m) (sparseFee G H t ν m) n := by
  let k := branches m
  let d := tower featureHeight k
  have b : lines (threshold m) ≤ k := by
    have u : 8*(threshold m+1) ≤ k := branches_cap m
    unfold lines
    omega
  have r : Within (repairGroup F k (sheets ν k) d) (repairGroup G k (sheets ν k) d) (probe n) :=
    (((a.shrink (query_le v le_rfl le_rfl h)).slice.sub k).booklet (sheets ν k*2^k)).booklet d
  have l : Within (lowFee F ν (threshold m) k) (lowFee G ν (threshold m) k) n :=
    (a.shrink (query_le v b (probe_ge n) h)).glue.booklet d
  exact (((r.sum (refl (joinFee (pinRow H k (2*4*5^(2*t))) d) _)).booklet 3).high
    (barrier t+1) m).sum l

def flat (b : ℕ) : Fare :=
  ⟨b,b,Amplifier.const (b+1) (Nat.succ_pos _),Amplifier.const (b+1) (Nat.succ_pos _)⟩

theorem flat_uniform {V : ℕ → ℕ} (v : Tame V) : Costs.Uniform (fun n => flat (V n)) :=
  let k : TameOn (fun n => Amplifier.const (V n + 1) (Nat.succ_pos _)) :=
    TameOn.constant (v.add (Tame.const 1)) (fun _ _ => le_rfl)
  ⟨v,v,k,k⟩

theorem bounded (a : total F n ≤ k) : Within F (flat k) n := by
  obtain ⟨b,c⟩ := max_le_iff.mp a
  obtain ⟨x,y⟩ := max_le_iff.mp b
  obtain ⟨z,d⟩ := max_le_iff.mp c
  exact ⟨x,y,fun _ e => (F.initial.mono e).trans (z.trans (Nat.le_succ _)),
    fun _ e => (F.gain.mono e).trans (d.trans (Nat.le_succ _))⟩

theorem estimate (a : Within F G n) (z : FitsFee G (ceiling u k)) (h : n ≤ k) :
    total F n ≤ u k := by
  have b : total F n ≤ u (max k n) :=
    max_le (max_le ((a.margin.trans z.margin).trans (u.mono (le_max_left ..)))
      ((a.steps.trans z.steps).trans (u.mono (le_max_left ..))))
      (max_le ((a.initial n le_rfl).trans (z.initial n)) ((a.gain n le_rfl).trans (z.gain n)))
  rwa [max_eq_left h] at b

end Within
end PaintCost
#print axioms PaintCost.Within.sparse

end
end SCG.Hardy
