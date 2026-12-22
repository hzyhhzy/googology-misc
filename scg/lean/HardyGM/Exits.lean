import HardyGM.FourRate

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

variable {Kc : GM19.Drawing S}
open GMT.Paint.Pivot

variable {side : Set S} {ω' : List α} {c' : Set W₀}
  {lab : Set W₀ → Option α}

structure Exits (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (C : Roster P (ColouredPainting χ)) (M : P.Pt → ℕ) (u₀ : Credit)
    (x : ColouredPainting χ) (ν : ℕ) : Prop where
  closed : stable C
  kept_all : Included C (kept C)
  smaller : SmallerCuts cap rot C M u₀ Rotated.blank (cutters ν) (sheets χ.Φ.V.ncard (cutters ν))
  same : SameCuts rot C M u₀ Rotated.blank (cutters ν) (sheets χ.Φ.V.ncard (cutters ν))
  side : ∀ s ∈ χ.Φ.longSides, ∀ l, IsBorderLabels x s l →
    SideCuts rot C M u₀ Rotated.blank (cutters ν) (sheets χ.Φ.V.ncard (cutters ν)) s l

def Interior (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (C : Roster P (ColouredPainting χ)) (hd : χ.IsDisjoint) (M : P.Pt → ℕ)
    (u₀ : Credit) (F : Fare) (x : ColouredPainting χ) (ν : ℕ) (triples : Bool) :=
  ∀ n, 8 ≤ n → 5^(2*x.Γ.E.ncard+2)*n ≤ ν →
    ∀ e ∈ x.Γ.E, GM19.Painting.IsInternal e → need triples e →
    Repair rot C hd M u₀ F (4*n*5^(2*x.Γ.E.ncard)+3)
      (internalFlaw (cap := cap) x.Γ.E.ncard n (tilde e).ncard (x.φ e))

theorem Exits.trials [Nonempty α] (e : S ≃ₜ SurfaceModel a₀ b₀ c₀)
    (ha : a₀ ≤ ν) (hb : b₀ ≤ ν) (hc : c₀ ≤ ν)
    (hv : χ.Φ.V.ncard ≤ ν) (ht : x.Γ.E.ncard ≤ ν) (l : B ≤ ν)
    (r : Exits cap rot C M u₀ x ν) (i : Interior cap rot C hd M u₀ F x ν triples)
    (c : FitsFee (fourFee ν χ.Φ.V.ncard) G) (w : FitsFee F G) :
    Trials rot C hd M u₀ G cap x B triples := by
  intro n hn _ bn ω p q
  have h := cutters_cap ν
  have v : ν ≤ cutters ν := by omega
  obtain ⟨cat⟩ := catalogue e (ha.trans v) (hb.trans v) (hc.trans v) (hv.trans v)
    (show cutters ν ≤ cutters ν from le_rfl)
  have small := (left_choice _ _).trans c
  have big := (right_choice _ _).trans c
  have f := bn.trans l
  have rep := ((rep_repair r.closed hd r.smaller cat
    (n := 5^(2*x.Γ.E.ncard+2)*n+1) (by omega)).more small).sub r.kept_all (fun _ a => a)
  refine ⟨rep,?_,?_,?_,?_⟩
  · intro a b
    exact ((dist_repair r.closed hd r.smaller cat (n := a) (by omega)).more small).sub
      r.kept_all (fun _ g => g)
  · intro a b
    exact ((free_repair r.closed hd r.same r.smaller cat (n := a) (by omega)).more small).sub
      r.kept_all (fun _ g => g)
  · intro t u
    have a := (q _ u).trans ht
    have b : n ≤ ν := (Nat.le_mul_of_pos_left _ (by positivity)).trans f
    have k := Nat.mul_le_mul (Nat.succ_le_succ a) (show n/2 ≤ ν+1 by omega)
    exact ((side_repair r.closed hd cat (n/2) (by omega) u (p t u) (r.side t u _ (p t u))
      (hv.trans v) (a.trans v) (Nat.mul_le_mul_left 8 k)).more big).sub r.kept_all (fun _ g => g)
  intro t u z
  by_cases a : need triples t
  · exact ((i n hn f t u z a).more w).sub (fun _ _ _ _ _ g => g) (fun _ g => g.2)
  obtain ⟨T,w,_⟩ := rep
  exact ⟨T,w,fun _ _ _ _ _ _ h => (a h.1).elim⟩

end PaintCost
#print axioms PaintCost.Exits.trials

end
end SCG.Hardy
