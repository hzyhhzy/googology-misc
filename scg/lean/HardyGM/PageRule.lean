import HardyGM.BasePage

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

def PageSpec (fixed : Bool) (N₀ n m : ℕ) (G : ℕ → ℕ → Prop) (F : Fare) :=
  ∀ {j : ℕ} {P : Upper.Frame j} {α S Shat : Type}
    [TopologicalSpace S] [TopologicalSpace Shat] [Nonempty α]
    {χ : ColourScheme S α} {M : P.Pt → ℕ} {u₀ : Credit}
    {rot : Pivot χ.Ω3} {D : Wallet P χ} {A : Set (ColouredPainting χ)}
    {v : List (α ⊕ α)} (_cap : IsCappedSurface S Shat), 2 ≤ j → v.length = n →
    difficulty Shat ≤ m → χ.Φ.V.ncard ≤ m → G (difficulty Shat) (numCuffs S) →
    Stamp fixed rot D v M u₀ → (fixed = true → Together A) → Paint.Protected A →
    Scarce A N₀ v → Check (D.page A) rot.flex M u₀ F

def belowSurface (_ : IsCappedSurface S Shat) (g k : ℕ) :=
  g < difficulty Shat ∨ g = difficulty Shat ∧ k < numCuffs S

theorem PageSpec.initial (h : ∀ j γ, Prior j τ γ) :
    PageSpec fixed N₀ 0 m G₀ (pageFee τ m) := by
  intro j P α S Shat _ _ _ χ M u₀ rot D A v cap l len g u _ p y q _
  have : T2Space S := χ.isSurface.2.1
  have : v = [] := List.length_eq_zero_iff.mp len
  subst v
  intro k Q f
  exact p.page h l cap g u y q f

theorem PageSpec.shrink (h : PageSpec fixed N₀ n m G₀ F)
    (e : ν ≤ m) (a : FitsFee F G)
    {R : ℕ → ℕ → Prop} (q : ∀ g k, g ≤ ν → k ≤ ν → R g k → G₀ g k) :
    PageSpec fixed N₀ n ν R G := by
  intro j P α S Shat _ _ _ χ M u₀ rot D A v cap l len g u z p y r b
  have : T2Space S := χ.isSurface.2.1
  have c : numCuffs S ≤ ν := (perimeter χ.isSurface χ.Φ).1.trans u
  intro k Q f
  exact Check.more (C := D.page A) (R := rot.flex)
    (h cap l len (g.trans e) (u.trans e) (q _ _ g c z) p y r b) a f

variable [T2Space S] [T2Space S']
  {ψ : S' → S} {Γ : GM19.Painting S} {hf : IsFeature χ.Φ K}
  {badge : α} {d₀ : FrameData χ.Φ Γ K ψ} {flip : Set S' → Bool}

theorem Stamp.project (p : Stamp fixed rot D₀ v M u₀) :
    Stamp (χ := fragScheme χ badge d₀ hf flip) fixed rot (D₀.project badge d₀ hf flip) v M u₀ := by
  refine ⟨⟨p.high,p.main,?_⟩,?_,⟨p.base.same,p.base.small⟩,?_⟩
  · intro i
    rw [Slice.same i]
    exact p.rim (Slice.old i)
  · intro q h
    cases q with
    | inl x => exact p.legal _ h
    | inr x => exact p.legal _ h
  cases fixed
  · have h : Stays rot D₀ v := p.move
    exact ⟨h.room,h.fixed,h.mobile⟩
  have h : rot = upright χ.Ω3 ∧ IsOrientableSurface S := p.move
  exact ⟨h.1,Critical.orient h.2 d₀⟩

variable [Nonempty α]

theorem Stamp.cuts (p : Stamp fixed rot D₀ v M u₀)
    (h : PageSpec fixed N₀ v.length ν (belowSurface cap) F)
    (l : 2 ≤ j) (g : difficulty Shat ≤ ν) (r : (χ.Φ.V.ncard+n)*m ≤ ν)
    (cl : IsPaintingClass χ A₀) (safe : Paint.Protected A₀)
    (few : Scarce A₀ N₀ v) :
    SmallerCuts cap rot (D₀.page A₀) M u₀ F n m := by
  intro S' Shat' _ _ _ _ K ψ hf i b Γ d cap' z badge flip _
  let χ' := fragScheme χ badge d hf flip
  let A' := imageSet A₀ badge d hf flip
  let D' := D₀.project badge d hf flip
  have a : difficulty Shat' ≤ difficulty Shat :=
    z.elim (fun h => h.le) (fun h => h.1.le)
  have cnt : χ'.Φ.V.ncard ≤ ν := (frame_count (a := badge) b d hf flip).2.1.trans
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_left i _)).trans r)
  have c : belowSurface cap (difficulty Shat') (numCuffs S') :=
    z.imp_right (fun h => ⟨h.1,h.2.1⟩)
  have b' : fixed = true → Together A' := by
    intro y
    subst fixed
    have o : rot = upright χ.Ω3 ∧ IsOrientableSurface S := p.move
    exact piece_together cl χ.isSurface hf badge d (fun x : Fiber A₀ K ψ => x.val)
      Fiber.mem Fiber.data Fiber.anchor flip (fun _ => o.2)
  have h' : Check (D'.page A') (Pivot.flex (χ := χ') rot) M u₀ F :=
    h cap' l rfl (a.trans g) cnt c p.project b'
      (Critical.protect safe (fun x : Fiber A₀ K ψ => x.val) Fiber.mem Fiber.data Fiber.anchor)
      (few.cut (fun x : Fiber A₀ K ψ => x.val) Fiber.mem Fiber.data Fiber.anchor)
  refine ⟨D'.page A',?_,Check.sub (C := D'.page A') (C' := kept (D'.page A'))
    (R := Pivot.flex (χ := χ') rot) h' (fun _ _ _ _ _ v => v.1)⟩
  rintro x e a _ t z L s ⟨⟨k,w,m⟩,_⟩
  exact ⟨Set.mem_range_self (⟨x,k,e,a⟩ : Fiber A₀ K ψ),Wallet.project_allows w e a,sliced m b e a⟩

end PaintCost
#print axioms PaintCost.Stamp.cuts
end
end SCG.Hardy
