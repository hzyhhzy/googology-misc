import HardyGM.Turns
import GM.Loss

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
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)}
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

namespace Wallet

variable {S' : Type} [TopologicalSpace S'] [T2Space S']
  {ψ : S' → S} {Γ : GM19.Painting S} {hf : IsFeature χ.Φ K}
  {badge : α} {d₀ : FrameData χ.Φ Γ K ψ} {flip : Set S' → Bool}
  {side : Set S} {lab : Set S' → Option α} {t L : ℕ}

def project (D : Wallet P χ) (badge : α) (d₀ : FrameData χ.Φ Γ K ψ)
    (hf : IsFeature χ.Φ K) (flip : Set S' → Bool) :
    Wallet P (fragScheme χ badge d₀ hf flip) where
  main := D.main
  rim i := D.rim (Slice.old i)
  value := D.value
  rate i := D.rate (Slice.old i)

omit [T2Space Shat] in
theorem project_allows [Nonempty S'] (v : (D₀.labels t L).Allows s x)
    (u : FrameData χ.Φ x.Γ K ψ) (a : IsAnchored x.Γ K) :
    ((D₀.project badge d₀ hf flip).labels t L).Allows s (fragPainting d₀ hf flip x u a) :=
  Slice.allowed v u a

omit [T2Space Shat] in
theorem Turns.project (h : D₀.Turns M d) :
    (D₀.project badge d₀ hf flip).Turns M d :=
  ⟨h.same,h.three⟩

omit [T2Space Shat] in
theorem projected (w : Balances D₀ M d a L₀) (badge : α) (d₀ : FrameData χ.Φ Γ K ψ)
    (hf : IsFeature χ.Φ K) (flip : Set S' → Bool) :
    ∃ V, Balances (D₀.project badge d₀ hf flip) M d a V := by
  let χ' := fragScheme χ badge d₀ hf flip
  let _ := χ'.Φ.finite_longSides.fintype
  let V := Slots.start (I := χ'.Φ.longSides) P (fun i => L₀.cost (Slice.old i))
    (fun i => L₀.valid _ (L₀.mem (Slice.old i)))
  refine ⟨V,w.main,fun i => ?_⟩
  rw [Slice.same i]
  exact w.rim (Slice.old i)

omit [T2Space Shat] in
theorem saved (w : Balances D₀ M d a L₀) (hd : χ.IsDisjoint)
    (u : ColouredPainting (fragScheme χ badge d₀ hf flip))
    (r : (fragScheme χ badge d₀ hf flip).IsRefinement χ) :
    ∃ V, Balances (D₀.project badge d₀ hf flip) M d a V ∧
      (V.value < L₀.value ∨ V.value = L₀.value ∧
        (fragScheme χ badge d₀ hf flip).Φ.shortSides.ncard < χ.Φ.shortSides.ncard) := by
  obtain ⟨i,h⟩ := Slice.loss hd u r
  let χ' := fragScheme χ badge d₀ hf flip
  let g : χ'.Φ.longSides → χ.Φ.longSides := Slice.old
  by_cases o : Function.Surjective g
  · refine ⟨L₀.keep g i,⟨w.main,fun t => ?_⟩,Or.inr ⟨rfl,h o⟩⟩
    rw [Slice.same t]
    exact w.rim (g t)
  unfold Function.Surjective at o
  push Not at o
  obtain ⟨t,z⟩ := o
  have : Finite χ'.Φ.longSides := χ'.Φ.finite_longSides.to_subtype
  obtain ⟨V,v,e⟩ := L₀.shrink t g (fun _ _ a _ => i a) (fun x => L₀.cost (g x))
    (fun _ _ => rfl) (fun x p => (z x p).elim) (fun x p => (z x p).elim)
  refine ⟨V,⟨w.main,fun t => ?_⟩,Or.inl v⟩
  rw [Slice.same t,e t]
  exact w.rim (g t)

end Wallet
end PaintCost
#print axioms PaintCost.Wallet.saved
#print axioms PaintCost.Wallet.projected

end
end SCG.Hardy
