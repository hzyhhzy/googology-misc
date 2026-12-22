import HardyGM.Parcels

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

variable {W₀ W₁ : Type} [TopologicalSpace W₀] [T2Space W₀] [TopologicalSpace W₁]
  {ψ : W₀ → S} {U'' : Roster P (Place χ)}

variable {l : List S} {Γ : GM19.Painting S} {hf : IsFeature χ.Φ K}
  {d₀ : FrameData χ.Φ Γ K ψ} {q₀ : ColouredPainting χ → Prop}

def pieces [Nonempty W₀] (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ)) (M : P.Pt → ℕ)
    (u₀ : Credit) (F : Fare) (m : ℕ)
    (hf : IsFeature χ.Φ K) (d₀ : FrameData χ.Φ Γ K ψ) (q : ColouredPainting χ → Prop) :=
  ∀ (a₀ : α) (flip : Set W₀ → Bool),
    IsPaperFlip χ.Φ K ψ d₀.pull.frag.isSurface flip →
    ∃ B : Roster P (ColouredPainting (fragScheme χ a₀ d₀ hf flip)),
      (∀ (x : ColouredPainting χ) (d : FrameData χ.Φ x.Γ K ψ) (a : IsAnchored x.Γ K),
        q x → ∀ t z L s, ((kept C).part t z L).on s x →
        (B.part t (sliceSize K.V.ncard m z) L).on s (fragPainting d₀ hf flip x d a)) ∧
      Check (kept B) (Pivot.flex (χ := fragScheme χ a₀ d₀ hf flip) rot) M u₀ F

def SmallerCuts (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (C : Roster P (ColouredPainting χ)) (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) (n m : ℕ) :=
  ∀ {W W' : Type} [TopologicalSpace W] [T2Space W] [Nonempty W] [TopologicalSpace W']
    (K : GM19.Drawing S) (ψ : W → S) (hf : IsFeature χ.Φ K),
    K.V.ncard ≤ n → SheetBound ψ m →
    ∀ {Γ : GM19.Painting S} (d : FrameData χ.Φ Γ K ψ)
      (cap' : IsCappedSurface W W'), smaller cap cap' →
      pieces rot C M u₀ F m hf d (fun _ => True)

omit [T2Space Shat] in
theorem SmallerCuts.local (h : SmallerCuts cap rot C M u₀ F n m) :
    Local cap rot C M u₀ F n m := by
  intro W W' _ _ _ _ K ψ hf k b p d a a₀ flip v cap' g
  obtain ⟨B,i,w⟩ := h K ψ hf k b (d p) cap' g a₀ flip v
  exact ⟨B,fun x => i _ (d x) (a x) trivial,w⟩

def parcelFee (F : Fare) (n m : ℕ) := subFee (sliceFee F n m) n

theorem parcel_less (v : d ≤ n) (k : e ≤ n) :
    FitsFee (subFee (sliceFee F d m) e) (parcelFee F n m) := by
  refine ⟨le_rfl,le_rfl,?_,?_⟩
  · intro t
    have r : codeCount e ≤ codeCount n :=
      (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.succ_le_succ k)) e).trans
        (Nat.pow_le_pow_right (by omega) k)
    exact Nat.add_le_add_left r _
  intro t
  have h : sliceSize d m t ≤ sliceSize n m t :=
    Nat.succ_le_succ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left v _)) _)
  exact Nat.add_le_add_right
    (max_le_max (Nat.mul_le_mul_right _ (F.gain.mono h)) le_rfl) _

theorem parcel_uniform {N V : ℕ → ℕ} (v : Costs.Uniform F') (h : Tame N) (g : Tame V) :
    Costs.Uniform (fun p => parcelFee (F' p) (N p) (V p)) :=
  outline_uniform (slice_uniform v h g) h

omit [T2Space Shat] in
theorem price_part [Nonempty W₀] [Nonempty α]
    (u : K.V.ncard ≤ n) (a : l.length ≤ n) (off : ∀ x y, ψ x = ψ y → ψ x ∉ K.U → x = y)
    (d : ∀ x : Place χ, IsCutPlace χ K ψ l θ x → FrameData χ.Φ x.P.Γ K ψ)
    (b : SheetBound ψ m)
    (r : ∀ x (v : IsCutPlace χ K ψ l θ x), pieces rot C M u₀ F m hf (d x v) q₀) :
    ReadyPlaces rot (cut K ψ l θ (kept C) (fun X => q₀ X.P)) M u₀ (parcelFee F n m) := by
  let a₀ : α := Classical.arbitrary α
  refine ReadyPlaces.more (place_bound a₀ hf off d (fun X => q₀ X.P) b ?_) (parcel_less u a)
  intro x v flip g
  obtain ⟨B,i,w⟩ := r _ v a₀ flip g
  exact ⟨B,fun y j t => i _ (d y j) j.anchored t,w⟩

end PaintCost
#print axioms PaintCost.price_part
#print axioms PaintCost.SmallerCuts.local

end
end SCG.Hardy
