import HardyGM.FeaturePrice
import GM.PivotLow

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

def available (C : Roster P (ColouredPainting χ)) := support C.all

def target (C : Roster P (ColouredPainting χ)) (K : GM19.Drawing S) :=
  (kept C).filter (hits K)

def smaller {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    (_ : IsCappedSurface S Shat) (_ : IsCappedSurface W W') :=
  difficulty W' < difficulty Shat ∨
    (difficulty W' = difficulty Shat ∧ numCuffs W < numCuffs S ∧
      (IsOrientableSurface W → IsOrientableSurface S))

def Local (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (C : Roster P (ColouredPainting χ)) (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare)
    (n m : ℕ) :=
  ∀ {W W' : Type} [TopologicalSpace W] [T2Space W] [Nonempty W] [TopologicalSpace W']
    (K : GM19.Drawing S) (ψ : W → S) (hf : IsFeature χ.Φ K),
    K.V.ncard ≤ n → SheetBound ψ m →
    ∀ (p : within K (available C))
      (d : ∀ x : within K (available C), FrameData χ.Φ x.val.Γ K ψ)
      (a : ∀ x : within K (available C), IsAnchored x.val.Γ K)
      (a₀ : α) (flip : Set W → Bool),
      IsPaperFlip χ.Φ K ψ (d p).pull.frag.isSurface flip →
      ∀ cap' : IsCappedSurface W W', smaller cap cap' →
      ∃ B : Roster P (ColouredPainting (fragScheme χ a₀ (d p) hf flip)),
        (∀ x : within K (available C), ∀ t z L s, ((kept C).part t z L).on s x.val →
          (B.part t (sliceSize K.V.ncard m z) L).on s
            (fragPainting (d p) hf flip x.val (d x) (a x))) ∧
        Check (kept B) (Pivot.flex (χ := fragScheme χ a₀ (d p) hf flip) rot) M u₀ F

theorem glue_less (a : k ≤ n) : FitsFee (glueFee F k m) (glueFee F n m) := by
  refine ⟨le_rfl,le_rfl,fun t => Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) a) _,?_⟩
  intro t
  change F.gain (sliceSize k m t)*1+_ ≤ F.gain (sliceSize n m t)*1+_
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (F.gain.mono
    (Nat.succ_le_succ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left a _)) _)))) _

omit [T2Space S] in
theorem target_price (a : ∀ _ : within K (available C),
    Check ((kept C).lift (fun x : within K (available C) => x.val))
      (fun x y => rot.flex x.val y.val) M u₀ F) :
    Check (target C K) rot.flex M u₀ F := by
  by_cases e : Nonempty (within K (available C))
  · let p := fun x => x ∈ available C ∧ hits K x
    have g : Check ((kept C).filter p) rot.flex M u₀ F := Check.cut (C := kept C) (R := rot.flex) p (a e.some)
    exact Check.sub (C := (kept C).filter p) (C' := target C K) g
      (fun _ _ _ s _ v => ⟨v.1,⟨s,C.forget v.1.1⟩,v.2⟩)
  exact Check.empty (C := target C K) (fun _ _ _ s x v => e ⟨⟨x,⟨s,C.forget v.1.1⟩,v.2⟩⟩)

def sheets (v n : ℕ) := 6*v+6*n+1

theorem copies [ConnectedSpace S] {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {ψ : Z → S} (h : IsFeature χ.Φ K) (v : K.V.ncard+K.E.ncard ≤ n)
    (u : IsSurface Z) (a : IsCutMap ψ K.U) :
    CopyBound ψ (sheets χ.Φ.V.ncard n) := by
  apply (feature_copies χ.isSurface h u a).mono
  have := (perimeter χ.isSurface χ.Φ).1
  unfold copyCap sheets
  omega

end PaintCost
#print axioms PaintCost.target_price
#print axioms PaintCost.copies
end
end SCG.Hardy
