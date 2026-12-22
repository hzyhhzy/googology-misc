import HardyGM.Supply
import HardyGM.Rigid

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

def highFee (F : Fare) (v t B : ℕ) :=
  settledFee (joinFee F (costs t v B)) (B+1)

open Rates
variable {a₀ b₀ c₀ : ℕ}

theorem firm (rot : Pivot χ.Ω3) (cap : IsCappedSurface S Shat)
    (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (ha : a₀ ≤ m) (hb : b₀ ≤ m)
    (g : Wide cap (stageBound m 0) x) : rot.Firm x := by
  rintro y ⟨t,l⟩
  exact ⟨t,initial_common cap e ha hb _ (rot.wide t g) _ l⟩

theorem Five.high (h : Five rot C hd M u₀ F cap x n B ω mask)
    (hn : 8 ≤ n) (he : Even n)
    (hw : ∀ side ∈ χ.Φ.longSides, IsBorderLabels x side (ω side))
    (hb : B = 5 ^ (2*x.Γ.E.ncard+2)*n)
    (g : Supply C M u₀)
    (fail : ∀ t z L s (d : TangleDatum cap χ), (C.part t z L).on s d.P →
      missedWith cap (offends x n mask) n ω d)
    (rigid : ∀ t z L s y, (C.part t z L).on s y → rot.Firm y) :
    Check ((kept C).filter (Wide cap B)) rot.flex M u₀
      (highFee F χ.Φ.V.ncard x.Γ.E.ncard B) := by
  obtain ⟨T,v,e⟩ := h.combine
  let A := C.filter (Wide cap B)
  have a : Check (kept A) rot.loose M u₀ (highFee F χ.Φ.V.ncard x.Γ.E.ncard B) :=
    quote (C := A) (cap := cap) hd (Nat.succ_pos _) v (g.sub (fun _ _ _ _ _ u => u.1))
      (fun t z L s _ u => e.settle hn he hw hb u.1 u.2 (fail t z L s))
  intro k Q f I X D N w c i time L z r act b src
  have p := a f X D r act b
    ⟨(fun s y d => ⟨⟨(src.on s y d).1.1,(src.on s y d).2⟩,(src.on s y d).1.2⟩),
      src.pos,src.size,src.clock⟩
  exact p.rename id (fun _ _ d => d) (fun _ _ _ => le_rfl)
    (fun _ _ _ d _ l => Or.imp (rigid _ _ _ _ _ (src.on _ _ d).1.1 _) id l)

end PaintCost
#print axioms PaintCost.Five.high

end
end SCG.Hardy
