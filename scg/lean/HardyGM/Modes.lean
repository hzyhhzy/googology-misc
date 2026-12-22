import HardyGM.ChartGroup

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

open GM19.TangleDatum
variable [T2Space S] [T2Space Shat] {F₀ : Set S} {Φ₀ : GM19.Frame ↥F₀ᶜ}
  {N₀ Z₀ V₀ : Set ↥F₀ᶜ} {ε : Set ↥F₀ᶜ → Bool}
  {tag₀ : ↥F₀ᶜ → Option ZData}
  {token : α ⊕ α} {D₁ : TangleDatum cap χ} {ξ : Rim.Arrows D₁ β}
  {R₀ : GM19.Slice F₀ D₁} {hX : IsSurface ↥F₀ᶜ} {hC : ConnectedSpace ↥F₀ᶜ}
  {hπ : π.IsWQO} {badge : α} {B₀ : ℕ}

def options (b : ℕ) : Set (Option ZData) := insert none (some '' zdataSet b)
def optionsBound (b : ℕ) := 2*(wheelCodes (2*b+3)*((2*b+3)*2))+1

theorem options_finite (b : ℕ) : (options b).Finite :=
  ((finite_zdataSet b).image _).insert _

theorem options_ncard (b : ℕ) : (options b).ncard ≤ optionsBound b := by
  let U := (univ : Set Bool)
  let X := ((Finset.range (2*b+3) : Finset ℕ) : Set ℕ)
  have v : zdataSet b ⊆ U ×ˢ codeSet (2*b+3) ×ˢ X ×ˢ U := by
    rintro ⟨a,t,l,k⟩ ⟨e,x⟩
    exact ⟨mem_univ _,e,Finset.mem_range.mpr (Nat.lt_succ_of_le x),mem_univ _⟩
  have s : U.Finite := finite_univ
  have f : X.Finite := Finset.finite_toSet _
  have g := ncard_le_ncard v (s.prod ((finite_codeSet _).prod (f.prod s)))
  have u : U.ncard = 2 := by simp [U]
  have x : X.ncard = 2*b+3 := by simp [X]
  simp only [ncard_prod,u,x] at g
  refine (ncard_insert_le ..).trans (Nat.succ_le_succ
    ((ncard_image_le (finite_zdataSet _)).trans (g.trans ?_)))
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (wheel_code_count _))

def modesBound (n b : ℕ) := 2^n * (2^n * (2^n * (optionsBound b)^n))

theorem modes_tame {N B : ℕ → ℕ} (p : Tame N) (q : Tame B) :
    Tame (fun x => modesBound (N x) (B x)) := by
  let d := Tame.const 2
  let t := (d.mul q).add (Tame.const 3)
  let a := (d.mul ((wheelCodes_tame.comp t).mul (t.mul d))).add (Tame.const 1)
  exact (d.pow p).mul ((d.pow p).mul ((d.pow p).mul (a.pow p)))

abbrev Modes (V : Set ↥F₀ᶜ) (b : ℕ) :=
  ↥(𝒫 V) × ↥(𝒫 V) × (↥(cuffs ↥F₀ᶜ) → Bool) × (↥V → ↥(options b))

omit [T2Space S] in
theorem modes_finite (v : V₀.Finite) (u : (cuffs ↥F₀ᶜ).Finite) :
    Finite (Modes V₀ B₀) := by
  have : Finite ↥V₀ := v.to_subtype
  have : Finite ↥(𝒫 V₀) := v.finite_subsets.to_subtype
  have : Finite ↥(cuffs ↥F₀ᶜ) := u.to_subtype
  have : Finite ↥(options B₀) := (options_finite _).to_subtype
  unfold Modes
  infer_instance

omit [T2Space S] in
theorem modes_card (v : V₀.Finite) (u : (cuffs ↥F₀ᶜ).Finite)
    (a : V₀.ncard ≤ n) (b : (cuffs ↥F₀ᶜ).ncard ≤ n) :
    Nat.card (Modes V₀ B₀) ≤ modesBound n B₀ := by
  have : Finite ↥V₀ := v.to_subtype
  have : Finite ↥(𝒫 V₀) := v.finite_subsets.to_subtype
  have : Finite ↥(cuffs ↥F₀ᶜ) := u.to_subtype
  have : Finite ↥(options B₀) := (options_finite _).to_subtype
  unfold Modes modesBound
  simp only [Nat.card_prod,Nat.card_fun,Nat.card_coe_set_eq,ncard_powerset _ v]
  rw [show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) a
  refine Nat.mul_le_mul h (Nat.mul_le_mul h (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) b) ?_))
  exact (Nat.pow_le_pow_left (options_ncard _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) a)

def wind (i : Modes V₀ B₀) (C : Set ↥F₀ᶜ) : Bool :=
  if h : C ∈ cuffs ↥F₀ᶜ then i.2.2.1 ⟨_,h⟩ else false

def badgeAt (i : Modes V₀ B₀) (v : ↥F₀ᶜ) : Option ZData :=
  if h : v ∈ V₀ then (i.2.2.2 ⟨_,h⟩).val else none

theorem modes_pick (x : Rim.Chart cap χ π F₀ B₀)
    (y : x.p.markN ⊆ V₀) (z : x.p.markZ ⊆ V₀) :
    ∃ i : Modes V₀ B₀, Rim.aligned i.1.val i.2.1.val (wind i) (badgeAt i) x := by
  let i : Modes V₀ B₀ := (⟨x.p.markN,y⟩,⟨x.p.markZ,z⟩,fun c => x.p.cuffDir c.val,
    fun a => ⟨x.p.ztag a.val,x.p.ztag_mem x.bound a.val⟩)
  refine ⟨i,rfl,rfl,fun C h => ?_,fun p h => ?_⟩
  · simp [wind,dite_eq_left h,i]
  simp [badgeAt,dite_eq_left (z h),i]

end PaintCost
#print axioms PaintCost.modes_card
#print axioms PaintCost.modes_pick

end
end SCG.Hardy
