import HardyGM.RowFare
import GM.InsideRepair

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

structure RimRate (cap : IsCappedSurface S Shat) (D : Wallet P χ)
    (A : Set (ColouredPainting χ)) (W : Load) (τ : StepRate) (u : Amplifier) (ℓ : ℕ)
    (q : α ⊕ α) (M : P.Pt → ℕ) (γ a : O) (u₀ : Credit) (n : ℕ) : Prop where
  earlier : ∀ k, Prior k τ γ
  step : StepLaw u τ
  proj : ProjectionLaw u τ
  gap : u₀.rank + Λ ≤ γ
  lower : (firstPart cap a false).start ≤ u₀.rank
  mark : Rim.legal χ q
  count : IsPaintingClass χ A
  spent : D.Spent M 2 ℓ q a
  base : 0 < W.floor
  pos : 0 < ℓ
  genus : difficulty Shat ≤ W.size ℓ
  bound : n ≤ 6*cutters (radius (W.size ℓ))
  vertices : χ.Φ.V.ncard ≤ n

omit [T2Space S] [T2Space Shat] in
theorem RimRate.context (g : RimRate cap D₀ A₀ W τ u ℓ token M γ a u₀ n)
    {Y : Family Q (Stamped β)} (f : Base P Q) (h : Ready (rowFee n B₀) Q N w c)
    (act : Active u₀ w c i) (amount : ∀ s, M (f.atP s) ≤ N s) (p : π.IsWQO)
    (arm : Posted w c Y (Stamped.rel π.le) N i rate) :
    WheelContext cap (D₀.pull f) A₀ W τ u ℓ token N γ a w c i Y rate π B₀ n := by
  have v : wheelCodes (2*B₀+3) + modesBound n B₀ + 2^(12*n+1)+1 ≤ c := h.seed
  exact ⟨g.earlier,g.step,g.proj,⟨(add_le_add_left g.lower _).trans g.gap,
    g.lower.trans act.low⟩,h.seen,h.room,g.mark,g.count,g.spent.pull f amount,
    p,arm,le_trans (Nat.le_add_right ..) ((Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans v)),g.base,g.pos,g.genus,g.bound⟩

def rowFamily (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (C : Family P (ColouredPainting χ)) (q : α ⊕ α) (K : GM19.Drawing S) (b : ℕ) :
    Family P (Place χ) where
  on s x := ∃ D : TangleDatum cap χ, C.on s D.P ∧
    ∃ r : Row D (Rim.label q) K b, x = r.place hd
  grow e := by
    rintro ⟨D,h,y⟩
    exact ⟨D,C.grow e h,y⟩

def rowRoster (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (C : Roster P (ColouredPainting χ)) (q : α ⊕ α) (K : GM19.Drawing S) (b : ℕ) :
    Roster P (Place χ) where
  all := rowFamily cap hd C.all q K b
  part t z L := rowFamily cap hd (C.part t z L) q K b
  forget := by
    rintro _ _ _ _ _ ⟨D,h,r⟩
    exact ⟨D,C.forget h,r⟩
  more := by
    rintro _ _ _ _ _ a b _ _ ⟨D,h,r⟩
    exact ⟨D,C.more a b h,r⟩

theorem ReadChart.grow (e : P.ext s s') {x : Rim.Chart cap χ π F₀ B₀} {t z L : ℕ}
    (r : ReadChart D₀ A₀ W τ u ℓ token Y' rate V₀ s x t z L) :
    ReadChart D₀ A₀ W τ u ℓ token Y' rate V₀ s' x t z L := by
  obtain ⟨p,a,g,b⟩ := r
  have y := ((D₀.labels t L).accepted A₀).grow e (x := x.D.P) ⟨p.member,p.labels⟩
  exact ⟨⟨y.1,y.2,p.size,p.since,p.large⟩,a,
    fun A h => (Wallet.permit Y' rate t L).grow e (g A h),b⟩

end PaintCost
#print axioms PaintCost.RimRate.context
end
end SCG.Hardy
