import HardyGM.Prior
import GM.DirectedCut
import GM.FewerParcel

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
variable [T2Space S] {m : ℕ}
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



variable {S' : Type} [TopologicalSpace S'] [T2Space S']
  {ψ : S' → S} {Γ : GM19.Painting S} {hf : IsFeature χ.Φ K}
  {badge : α} {d₀ : FrameData χ.Φ Γ K ψ} {flip : Set S' → Bool}
  {side : Set S} {lab : Set S' → Option α} {t L : ℕ}

variable {Shat' : Type} [TopologicalSpace Shat'] {cap' : IsCappedSurface S' Shat'}
  {d' : ℕ} [Nonempty S']

structure Fiber (A : Set (ColouredPainting χ)) (K : GM19.Drawing S) (ψ : S' → S) where
  val : ColouredPainting χ
  mem : val ∈ A
  data : FrameData χ.Φ val.Γ K ψ
  anchor : IsAnchored val.Γ K

def imageSet (A : Set (ColouredPainting χ)) (badge : α) (d₀ : FrameData χ.Φ Γ K ψ)
    (hf : IsFeature χ.Φ K) (flip : Set S' → Bool) :=
  Set.range fun x : Fiber A K ψ => fragPainting (a₀ := badge) d₀ hf flip x.val x.data x.anchor

variable {G₀ : Wallet P (fragScheme χ badge d₀ hf flip)}

theorem Method.slice (m : Method rot D₀ A₀ M d triples)
    (cl : IsPaintingClass χ A₀)
    (o : triples = false → IsOrientableSurface S' → IsOrientableSurface S)
    (i : G₀.main = D₀.main) (r : G₀.value = D₀.value) :
    Method (χ := fragScheme χ badge d₀ hf flip) rot G₀ (imageSet A₀ badge d₀ hf flip) M d triples ∧
    Eligible (χ := fragScheme χ badge d₀ hf flip) rot G₀ (imageSet A₀ badge d₀ hf flip) triples := by
  have s : triples = true → G₀.Turns M d := by
    intro e
    have h := m.turns e
    rcases G₀ with ⟨Y,U,z,w⟩
    change Y = D₀.main at i
    change z = D₀.value at r
    subst Y z
    exact ⟨h.same,h.three⟩
  have z : triples = true → Paint.Protected (imageSet A₀ badge d₀ hf flip) :=
    fun e => Critical.protect (m.safe e) (fun x : Fiber A₀ K ψ => x.val)
      Fiber.mem Fiber.data Fiber.anchor
  rcases m.way with ⟨rfl,b⟩|⟨e,a⟩
  · have h : IsOrientableSurface S' → IsOrientableSurface S := by
      cases triples
      · exact o rfl
      exact fun _ => b rfl
    refine ⟨⟨Or.inl ⟨rfl,fun e => Critical.orient (b e) d₀⟩,s,z⟩,Or.inl ?_⟩
    exact piece_together cl χ.isSurface hf badge d₀ (fun x : Fiber A₀ K ψ => x.val)
      Fiber.mem Fiber.data Fiber.anchor flip h
  have v : ∀ t L, Pivot.Room (χ := fragScheme χ badge d₀ hf flip) rot (G₀.labels t L) ∧ Pivot.Mobile (χ := fragScheme χ badge d₀ hf flip) rot (G₀.labels t L) := by
    intro t L
    unfold Wallet.labels
    rw [i,r]
    exact ⟨(a t L).1,(a t L).2⟩
  exact ⟨⟨Or.inr ⟨e,v⟩,s,z⟩,Or.inr ⟨e,v⟩⟩

end PaintCost
#print axioms PaintCost.Method.slice

end
end SCG.Hardy
