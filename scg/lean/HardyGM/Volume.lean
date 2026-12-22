import HardyGM.Scene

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

variable {U₁ : ℕ → Fare} {p₀ : O} {v₀ : Credit}

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {d' : ℕ}

def portion (n : ℕ) := (n+girth n)*sheets n (girth n)
def scaleAt (n : ℕ) := 100*(n+portion n+2)

theorem portion_tame : Tame portion :=
  let g := cutters_tame.comp radius_tame
  (Tame.var.add g).mul (sheets_tame Tame.var g)

theorem scale_tame : Tame scaleAt :=
  (Tame.const 100).mul ((Tame.var.add portion_tame).add (Tame.const 2))

theorem radius_mono : Monotone radius := by
  intro n r u
  exact max_le (u.trans (radius_ge _)) (radius_cap u u)

theorem girth_mono : Monotone girth := by
  intro n r u
  have v := Nat.succ_le_succ (radius_mono u)
  exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul v v)

theorem sheets_mono (x : n ≤ k) (y : m ≤ d) : sheets n m ≤ sheets k d := by
  unfold sheets
  omega

theorem portion_fit (p : ν ≤ n) (q : k ≤ girth n) (u : r ≤ k) (w : e ≤ n) :
    (e+r)*sheets ν k ≤ portion n :=
  Nat.mul_le_mul (Nat.add_le_add w (u.trans q)) (sheets_mono p q)

theorem enough (h : ∀ n, scaleAt n ≤ τ n)
    (p : ν ≤ n) (q : k ≤ girth n) (u : r ≤ k) (w : e ≤ n) :
    sliceSize r (sheets ν k) e ≤ τ n := by
  have v := portion_fit p q u w
  change (e+r)*sheets ν k+e+1 ≤ τ n
  have z := h n
  unfold scaleAt at z
  omega

theorem enough_mass (h : ∀ n, scaleAt n ≤ τ n)
    (p : j ≤ n) (q : d ≤ n+2) (u : k ≤ n) (w : e ≤ portion n) :
    mass j d k e ≤ τ n := by
  have z := h n
  unfold scaleAt at z
  unfold mass
  omega

theorem make_load [T2Space S'] (χ' : ColourScheme S' β) (cap' : IsCappedSurface S' Shat')
    (W : Load) (τ : StepRate) (ℓ j d : ℕ) (triples : Bool)
    (l : mass j d (difficulty Shat') χ'.Φ.V.ncard ≤ τ (W.size ℓ)) (h : 0 < W.floor) :
    ∃ W' : Load, Scene cap' χ' W' j d triples ∧ W'.floor = (if ℓ = 0 then W.floor else ℓ+1) ∧
      ∀ t, W'.size t = τ (W.size (max t ℓ)) := by
  let z := fun t => τ (W.size (max t ℓ))
  have w : Monotone z := fun a b h => τ.mono (W.grow (max_le_max h le_rfl))
  have v : ∀ t, t ≤ z t := fun t =>
    (le_max_left ..).trans ((W.input _).trans (τ.up _).le)
  have z0 : z 0 = τ (W.size ℓ) := by simp [z]
  have u : numCuffs S' + extra triples ≤ z 0 := by
    have c : numCuffs S' ≤ χ'.Φ.V.ncard := (perimeter χ'.isSurface χ'.Φ).1
    unfold mass at l
    unfold extra
    split <;> omega
  have g : difficulty Shat' ≤ z 0 := by unfold mass at l;omega
  refine ⟨⟨z,_,_,if ℓ = 0 then W.floor else ℓ+1,w,v,u,g⟩,⟨l.trans_eq z0.symm,rfl,rfl,?_⟩,
    rfl,fun _ => rfl⟩
  dsimp only
  split <;> omega

end PaintCost
#print axioms PaintCost.make_load

end
end SCG.Hardy
